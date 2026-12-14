// Port of interp/dumpglob.ml: dump of globalization information (the
// [.glob] file format used by coqdoc).
//
// Deviations:
// * [ref_type] is [RefType] with constructors RefInductive | RefRecursive
//   | RefMethod | RefVariable (the OCaml names Inductive/Recursive/Method/
//   Variable clash with other constructors of the package);
//   [VarInternalizationType] (Constrintern.var_internalization_type) is an
//   alias of it.
// * [glob_output] keeps its constructors (NoGlob | Feedback | MultFiles |
//   File); [glob_file] is [GlobFile].
// * Output channels. No file I/O is available to this package, so the
//   OCaml [out_channel] is the abstract [GlobChannel] record of two
//   closures ([output_string], [close_out]). Channels are created by the
//   settable hook [set_glob_open_out] ([open_out] in OCaml); the default
//   hook writes into an in-memory buffer per file name, readable with
//   [glob_buffer_contents] (a fresh [open_out] truncates the buffer, as
//   [open_out] truncates the file). The digest of the [.v] file written by
//   [MultFiles] ([Digest.to_hex (Digest.file vfile)]) is computed by the
//   settable hook [set_glob_digest_file]; its default aborts, since there
//   is neither file access nor MD5 here. Both hooks may raise (OCaml's
//   [Sys_error]), so [push_output] and [with_glob_output] raise.
// * [Names.DirPath.to_string] is [DirPath::to_string_ocaml] (which prints
//   "<>" for the empty path, as OCaml does).
// * [with_glob_output g f ()] takes no trailing unit (it is called
//   directly); the output is popped with [errdefer] when [f] raises.
// * [continue] (a reserved word, deprecated alias of [pop_output]) is
//   [continue_].
// * [pop_output] on an empty stack is an anomaly in OCaml: [abort].
// * [Filename.chop_extension] is the private [dglob_chop_extension]
//   ([Invalid_argument] on a name without extension: [abort]).
// * [Not_found] escaping from [Nametab.path_of_global],
//   [Nametab.path_of_abbreviation], [Decls.variable_secpath] and
//   [Nametab.CustomEntries.to_path] propagates as [@library.NotFound]
//   ([add_glob], [add_glob_kn], [dump_secvar], [dump_notation_location],
//   [dump_notation] raise it, as in OCaml).
// * [Notation.notation_location] (Notation is not ported yet) is written
//   structurally as [((DirPath, DirPath, Loc?), String)].
// * The notation key is cooked character by character (OCaml works on the
//   bytes of the UTF-8 string; non-ASCII characters are copied unchanged in
//   both cases).

///|
/// [ref_type]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum RefType {
  RefInductive
  RefRecursive
  RefMethod
  RefVariable
}

///|
/// [Constrintern.var_internalization_type] (= [Dumpglob.ref_type]).
pub type VarInternalizationType = RefType

///|
/// [string_of_refty]
fn dglob_string_of_refty(t : RefType) -> String {
  match t {
    RefInductive => "ind"
    RefRecursive => "def"
    RefMethod => "meth"
    RefVariable => "var"
  }
}

///|
/// [glob_file]
#derive(Eq, Debug)
pub(all) struct GlobFile {
  vfile : String
  vofile : String
}

///|
/// [glob_output]
#derive(Eq, Debug)
pub(all) enum GlobOutput {
  NoGlob
  Feedback
  /// one glob file per .v file
  MultFiles(GlobFile)
  /// Single file for all coqc arguments
  File(String)
}

///|
/// An output channel ([out_channel]).
pub(all) struct GlobChannel {
  output_string : (String) -> Unit
  close_out : () -> Unit
}

///|
/// In-memory files written by the default [open_out] hook.
let dglob_buffers : Map[String, StringBuilder] = Map([])

///|
/// The contents written so far by the default [open_out] hook to the file
/// [name], if it was opened.
pub fn glob_buffer_contents(name : String) -> String? {
  match dglob_buffers.get(name) {
    Some(b) => Some(b.to_string())
    None => None
  }
}

///|
fn dglob_default_open_out(name : String) -> GlobChannel {
  let b = StringBuilder()
  dglob_buffers.set(name, b)
  { output_string: s => b.write_string(s), close_out: () => () }
}

///|
/// [open_out]
let dglob_open_out : Ref[(String) -> GlobChannel raise] = Ref(name => {
  dglob_default_open_out(name)
})

///|
/// Install the function opening an output file (OCaml [open_out], which
/// raises [Sys_error]).
pub fn set_glob_open_out(f : (String) -> GlobChannel raise) -> Unit {
  dglob_open_out.val = f
}

///|
/// [Digest.to_hex (Digest.file f)]
let dglob_digest_file : Ref[(String) -> String raise] = Ref(f => abort(
  "Dumpglob: no file digest function installed (set_glob_digest_file) for " +
  f,
))

///|
/// Install the function computing the hexadecimal MD5 digest of a file
/// (OCaml [Digest.to_hex (Digest.file f)], which raises [Sys_error]).
pub fn set_glob_digest_file(f : (String) -> String raise) -> Unit {
  dglob_digest_file.val = f
}

///|
/// [Cache]: payloads already written.
type DglobCache = Ref[@sorted_set.SortedSet[String]]

///|
/// [Cache.make]
fn dglob_cache_make() -> DglobCache {
  Ref(@sorted_set.SortedSet::empty())
}

///|
/// [Cache.with_cache]
fn dglob_with_cache(
  cache : DglobCache,
  data : String,
  f : (String) -> Unit,
) -> Unit {
  if cache.val.contains(data) {
    ()
  } else {
    cache.val = cache.val.insert(data)
    f(data)
  }
}

///|
/// [glob_state]
priv enum DglobState {
  StNoGlob
  StFeedback
  StChannel(GlobChannel, DglobCache)
}

///|
/// [glob_output]: the stack of outputs.
let dglob_output : Ref[@list.List[DglobState]] = Ref(@list.List([]))

///|
/// [get_output]
fn dglob_get_output() -> DglobState {
  match dglob_output.val {
    Empty => StNoGlob
    More(g, ..) => g
  }
}

///|
/// [Filename.chop_extension]
fn dglob_chop_extension(name : String) -> String {
  let chars = name.to_array()
  let mut i = chars.length() - 1
  while i >= 0 && chars[i] != '.' && chars[i] != '/' {
    i = i - 1
  }
  guard i >= 0 && chars[i] == '.' else {
    abort("Filename.chop_extension: " + name)
  }
  String::from_array(chars[0:i])
}

///|
/// [push_output o]: temporarily overrides the output location to [o]. The
/// original output can be restored using [pop_output]. Raises the errors
/// of [open_out] and of the digest ([Sys_error]).
pub fn push_output(g : GlobOutput) -> Unit raise {
  let g = match g {
    NoGlob => StNoGlob
    Feedback => StFeedback
    MultFiles({ vofile, vfile }) => {
      let ch = (dglob_open_out.val)(dglob_chop_extension(vofile) + ".glob")
      (ch.output_string)("DIGEST ")
      (ch.output_string)((dglob_digest_file.val)(vfile))
      (ch.output_string)("\n")
      StChannel(ch, dglob_cache_make())
    }
    File(f) => {
      let ch = (dglob_open_out.val)(f)
      (ch.output_string)("DIGEST NO\n")
      StChannel(ch, dglob_cache_make())
    }
  }
  dglob_output.val = dglob_output.val.prepend(g)
}

///|
/// [pop_output]: restores the original output that was overridden by
/// [push_output].
pub fn pop_output() -> Unit {
  match dglob_output.val {
    Empty => abort("No output left to pop")
    More(hd, tail=ds) => {
      match hd {
        StNoGlob | StFeedback => ()
        StChannel(ch, _) => (ch.close_out)()
      }
      dglob_output.val = ds
    }
  }
}

///|
/// [pause]: alias for [push_output NoGlob].
pub fn pause() -> Unit {
  // [push_output NoGlob], which cannot raise
  dglob_output.val = dglob_output.val.prepend(StNoGlob)
}

///|
/// [continue]: deprecated alias for [pop_output].
pub fn continue_() -> Unit {
  pop_output()
}

///|
/// [with_glob_output g f ()]
pub fn[A] with_glob_output(g : GlobOutput, f : () -> A raise) -> A raise {
  push_output(g)
  errdefer pop_output()
  let res = f()
  pop_output()
  res
}

///|
/// [dump ()]
pub fn dump() -> Bool {
  !(dglob_get_output() is StNoGlob)
}

///|
/// [dump_string]
pub fn dump_string(s : String) -> Unit {
  match dglob_get_output() {
    StNoGlob | StFeedback => ()
    StChannel(ch, _) => (ch.output_string)(s)
  }
}

///|
/// [type_of_logical_kind]
fn dglob_type_of_logical_kind(k : LogicalKind) -> String {
  match k {
    IsDefinition(def) =>
      match def {
        Definition | Let | LetContext => "def"
        Coercion => "coe"
        SubClass => "subclass"
        CanonicalStructure => "canonstruc"
        Example => "ex"
        Fixpoint => "def"
        CoFixpoint => "def"
        Scheme => "scheme"
        StructureComponent => "proj"
        IdentityCoercion => "coe"
        Instance => "inst"
        Method => "meth"
      }
    IsAssumption(a) =>
      match a {
        Definitional => "defax"
        Logical => "prfax"
        Conjectural => "prfax"
        Context => "prfax"
      }
    IsProof(_) => "thm"
    IsPrimitive => "prim"
    IsSymbol => "symb"
  }
}

///|
/// [type_of_global_ref]
pub fn type_of_global_ref(gr : @kernel.GlobRef) -> String {
  if @pretyping.is_class(@library.Global::env(), gr) {
    "class"
  } else {
    match gr {
      ConstRef(cst) => {
        let knd = constant_kind(@library.Global::env(), cst) catch {
          @library.NotFound => IsDefinition(Definition)
        }
        dglob_type_of_logical_kind(knd)
      }
      VarRef(v) => {
        let knd = variable_kind(v) catch {
          @library.NotFound => IsDefinition(Definition)
        }
        "var" + dglob_type_of_logical_kind(knd)
      }
      IndRef(ind) => {
        let (mib, oib) = @kernel.lookup_mind_specif(
          @library.Global::env(),
          ind,
        )
        if !(oib.mind_record is NotRecord) {
          match mib.mind_finite {
            Finite => "indrec"
            BiFinite => "rec"
            CoFinite => "corec"
          }
        } else {
          match mib.mind_finite {
            Finite => "ind"
            BiFinite => "variant"
            CoFinite => "coind"
          }
        }
      }
      ConstructRef(_) => "constr"
    }
  }
}

///|
/// [remove_sections]
fn dglob_remove_sections(dir : @kernel.DirPath) -> @kernel.DirPath {
  let cwd = @library.dirpath_of_path(@library.Lib::cwd_except_section())
  if @library.is_dirpath_prefix_of(cwd, dir) {
    // Not yet (fully) discharged
    cwd
  } else {
    // Theorem/Lemma outside its outer section of definition
    dir
  }
}

///|
/// [interval]
fn dglob_interval(loc : @lib.Loc) -> (Int, Int) {
  let (loc1, loc2) = loc.unloc()
  (loc1, loc2 - 1)
}

///|
/// [dump_ref]
fn dglob_dump_ref(
  loc? : @lib.Loc,
  filepath : String,
  modpath : String,
  ident : String,
  ty : String,
) -> Unit {
  match dglob_get_output() {
    StFeedback =>
      if loc is Some(loc) {
        @lib.Feedback::feedback(GlobRef(loc, filepath, modpath, ident, ty))
      }
    StNoGlob => ()
    StChannel(_, cache) =>
      if loc is Some(loc) {
        let (bl, el) = dglob_interval(loc)
        let payload = "R\{bl}:\{el} \{filepath} \{modpath} \{ident} \{ty}\n"
        dglob_with_cache(cache, payload, dump_string)
      }
  }
}

///|
/// [dump_reference]
pub fn dump_reference(loc? : @lib.Loc, ident : String, ty : RefType) -> Unit {
  let filepath = @library.Lib::library_dp().to_string_ocaml()
  dglob_dump_ref(loc?, filepath, "<>", ident, dglob_string_of_refty(ty))
}

///|
/// [dump_secvar]
pub fn dump_secvar(loc? : @lib.Loc, id : String) -> Unit raise @library.NotFound {
  dump_reference(
    loc?,
    @library.string_of_qualid(variable_secpath(id)),
    RefVariable,
  )
}

///|
/// [dump_end_section]
pub fn dump_end_section(loc? : @lib.Loc, modpath : String) -> Unit {
  let filepath = @library.Lib::library_dp().to_string_ocaml()
  dglob_dump_ref(loc?, filepath, modpath, "<>", "sec")
}

///|
/// [Names.DirPath.make l] where [l] is innermost first (OCaml order of
/// [Lib.split_modpath]); the port's dirpaths are outermost first.
fn dglob_dirpath_of_rev_ids(l : Array[String]) -> @kernel.DirPath {
  let ids = l.copy()
  ids.rev_in_place()
  @kernel.DirPath::make(ids)
}

///|
/// [dump_modref]
pub fn dump_modref(loc? : @lib.Loc, mp : @kernel.ModPath, ty : String) -> Unit {
  let (dp, l) = @library.Lib::split_modpath(mp)
  let filepath = dp.to_string_ocaml()
  let modpath = dglob_dirpath_of_rev_ids(l).to_string_ocaml()
  dglob_dump_ref(loc?, filepath, modpath, "<>", ty)
}

///|
/// [dump_libref]
pub fn dump_libref(loc? : @lib.Loc, dp : @kernel.DirPath, ty : String) -> Unit {
  dglob_dump_ref(loc?, dp.to_string_ocaml(), "<>", "<>", ty)
}

///|
/// [cook_notation]: we encode notations so that they are space-free and
/// still human-readable:
/// - all spaces are replaced by _
/// - all _ denoting a non-terminal symbol are replaced by x
/// - all terminal tokens are surrounded by single quotes, including '_'
///   which already denotes terminal _
/// - all single quotes in terminal tokens are doubled
/// - characters < 32 are represented by '^A, '^B, '^C, etc
/// The output is decoded in function Index.prepare_entry of coqdoc.
fn dglob_cook_notation(
  ntn : Notation,
  sc : String?,
) -> String raise @library.NotFound {
  let { ntn_entry: from, ntn_key: df } = ntn
  let df = df.to_array()
  let out = StringBuilder()
  let l = df.length() - 1
  let mut i = 0
  while i <= l {
    guard df[i] != ' ' else { abort("Dumpglob.cook_notation: space") }
    if df[i] == '_' && (i == l || df[i + 1] == ' ') {
      // Next token is a non-terminal
      out.write_char('x')
      i = i + 1
    } else {
      // Next token is a terminal
      out.write_char('\'')
      while i <= l && df[i] != ' ' {
        if df[i] < ' ' {
          let c = ('A'.to_int() + df[i].to_int() - 1).unsafe_to_char()
          out.write_string("'^")
          out.write_char(c)
          i = i + 1
        } else {
          if df[i] == '\'' {
            out.write_char('\'')
          }
          out.write_char(df[i])
          i = i + 1
        }
      }
      out.write_char('\'')
    }
    if i <= l {
      out.write_char('_')
      i = i + 1
    }
  }
  let df = out.to_string()
  let df_sc = match sc {
    Some(sc) => ":" + sc + ":" + df
    _ => "::" + df
  }
  match from {
    InCustomEntry(from) => {
      let sp = @library.custom_entries.to_path(from)
      ":" + @library.string_of_path(sp) + df_sc
    }
    InConstrEntry => ":" + df_sc
  }
}

///|
/// [dump_notation_location posl df (((path,secpath,_),_),sc)]
pub fn dump_notation_location(
  posl : @list.List[(Int, Int)],
  df : Notation,
  loc_sc : (((@kernel.DirPath, @kernel.DirPath, @lib.Loc?), String), String?),
) -> Unit raise @library.NotFound {
  let (((path, secpath, _), _), sc) = loc_sc
  if dump() {
    let path = path.to_string_ocaml()
    let secpath = secpath.to_string_ocaml()
    let df = dglob_cook_notation(df, sc)
    posl.each(l => dglob_dump_ref(
      loc=@lib.Loc::make_loc(l.0, l.1),
      path,
      secpath,
      df,
      "not",
    ))
  }
}

///|
/// [add_glob_gen]
fn dglob_add_glob_gen(
  loc? : @lib.Loc,
  sp : @library.FullPath,
  lib_dp : @kernel.DirPath,
  ty : String,
) -> Unit {
  if dump() {
    let (mod_dp, id) = @library.repr_path(sp)
    let mod_dp = dglob_remove_sections(mod_dp)
    let mod_dp_trunc = @library.drop_dirpath_prefix(lib_dp, mod_dp)
    let filepath = lib_dp.to_string_ocaml()
    let modpath = mod_dp_trunc.to_string_ocaml()
    let ident = id
    dglob_dump_ref(loc?, filepath, modpath, ident, ty)
  }
}

///|
/// [add_glob]
pub fn add_glob(
  loc? : @lib.Loc,
  ref_ : @kernel.GlobRef,
) -> Unit raise @library.NotFound {
  if dump() {
    let sp = @library.Nametab::path_of_global(ref_)
    let lib_dp = @library.Lib::library_part(ref_)
    let ty = type_of_global_ref(ref_)
    dglob_add_glob_gen(loc?, sp, lib_dp, ty)
  }
}

///|
/// [mp_of_kn]
fn dglob_mp_of_kn(kn : @kernel.KerName) -> @kernel.ModPath {
  MPdot(kn.modpath, kn.label)
}

///|
/// [ModPath.dp]: the library part of a module path.
fn dglob_modpath_dp(mp : @kernel.ModPath) -> @kernel.DirPath {
  match mp {
    MPfile(sl) => sl
    MPbound(mbid) => mbid.dp
    MPdot(mp, _) => dglob_modpath_dp(mp)
  }
}

///|
/// [add_glob_kn]
pub fn add_glob_kn(
  loc? : @lib.Loc,
  kn : @kernel.KerName,
) -> Unit raise @library.NotFound {
  if dump() {
    let sp = @library.Nametab::path_of_abbreviation(kn)
    let lib_dp = dglob_modpath_dp(dglob_mp_of_kn(kn))
    dglob_add_glob_gen(loc?, sp, lib_dp, "abbrev")
  }
}

///|
/// [dump_def]
fn dglob_dump_def(
  loc? : @lib.Loc,
  ty : String,
  secpath : String,
  id : String,
) -> Unit {
  if loc is Some(loc) {
    if dglob_get_output() is StFeedback {
      @lib.Feedback::feedback(GlobDef(loc, id, secpath, ty))
    } else {
      let (bl, el) = dglob_interval(loc)
      dump_string("\{ty} \{bl}:\{el} \{secpath} \{id}\n")
    }
  }
}

///|
/// [dump_definition]
pub fn dump_definition(lid : @lib.CAst[String], sec : Bool, s : String) -> Unit {
  dglob_dump_def(
    loc?=lid.loc,
    s,
    @library.Lib::current_dirpath(sec).to_string_ocaml(),
    lid.v,
  )
}

///|
/// [dump_constraint]
pub fn dump_constraint(
  lna : @lib.CAst[@kernel.Name],
  sec : Bool,
  ty : String,
) -> Unit {
  match lna.v {
    Name(id) => dump_definition(@lib.CAst::make(loc?=lna.loc, id), sec, ty)
    Anonymous => ()
  }
}

///|
/// [dump_moddef]
pub fn dump_moddef(loc? : @lib.Loc, mp : @kernel.ModPath, ty : String) -> Unit {
  let (_, l) = @library.Lib::split_modpath(mp)
  let mp = dglob_dirpath_of_rev_ids(l).to_string_ocaml()
  dglob_dump_def(loc?, ty, "<>", mp)
}

///|
/// [dump_notation]
pub fn dump_notation(
  ntn : @lib.CAst[Notation],
  sc : String?,
  sec : Bool,
) -> Unit raise @library.NotFound {
  if ntn.loc is Some(loc) {
    // We dump the location of the opening '"'
    let i = loc.unloc().0
    let location = @lib.Loc::make_loc(i, i + 1)
    dglob_dump_def(
      loc=location,
      "not",
      @library.Lib::current_dirpath(sec).to_string_ocaml(),
      dglob_cook_notation(ntn.v, sc),
    )
  }
}

///|
/// [dump_binding]
pub fn dump_binding(loc? : @lib.Loc, uid : String) -> Unit {
  dglob_dump_def(loc?, "binder", "<>", uid)
}
