// Port of plugins/extraction/extract_env.ml (+ extract_env.mli), second
// part: the input/output primitives (Part II) and the extraction commands
// (Part III). See extract_env.mbt for the first part.
//
// Deviations:
// - Files are written through the output file system of the toplevel
//   ([@vernac.system_open_out], the hook installed with
//   [@vernac.set_output_file_system]; [System.mkdir] is
//   [@vernac.system_mkdir], used by Table's [output_directory]). OCaml's
//   [Format] formatters are [@vernac.Formatter]s: [Topfmt.with_output_to]
//   for a file, a formatter on a [StringBuilder] for the buffer of
//   Recursive Extraction, a formatter discarding its output for the dry
//   runs. [pp_with ft a; pp_with ft b; pp_print_flush ft ()] prints
//   [a ++ b] (the same output: [Pp.(++)] is a plain sequence), except that
//   [a] alone is printed when computing [b] raises, as upstream.
// - [Filename.chop_suffix] is [xenv_chop_suffix]; the other [Filename]
//   functions are those of src/boot.
// - The registrations of the built-in languages (the [let () =] of Part
//   II) are the function [init_extract_env_1], called by init_order.mbt.
// - [Extraction TestCompile] (for the test-suite: upstream extracts to a
//   temporary file, runs [ocamlfind ocamlc -package zarith -c] on the
//   .mli and .ml files, removes the files and prints "Extracted code
//   successfully compiled"): there is no way to run an external command
//   here (no process spawning in the port, no command hook in src/vernac
//   or src/toplevel). The extraction is done as upstream into the
//   temporary .ml/.mli files ([Filename.temp_file "testextraction" ".ml"]
//   is "$TMPDIR/testextractionN.ml", N a counter, TMPDIR defaulting to
//   /tmp), but these files are kept in memory (they are removed at the end
//   upstream, so no file is left either way); then, instead of compiling
//   them, the warning "extraction-test-compile-skipped" (category
//   extraction) says that the code was extracted but not compiled, and the
//   success message is not printed. The errors of the extraction itself
//   (and the "This command only works with OCaml extraction" check) are
//   upstream's.
// - [locate_ref] returns the private enum [XenvLocated] instead of an
//   [Either.t]; [Nametab.locate_module]'s [Not_found] is
//   [@clib.NotFound]; the handlers of [Nametab.GlobalizationError] and
//   [UserError] look through located errors (PORTING.md, "Located
//   errors").
// - [init ?inner ~modular ~library ()] is [xenv_init(inner?, modular~,
//   library~)] ([init] is reserved in MoonBit); [compile] and [remove] are
//   not ported (see Extraction TestCompile above); [default_id],
//   [formatter], [get_comment], [warns], [locate_ref], [locate_refs],
//   [full_extr] carry the [xenv_] prefix only where the name is taken
//   ([xenv_formatter]).
// - The labelled [~opaque_access] / [~pstate] arguments are labelled
//   arguments.

///|
/// The registrations of the built-in backends (Part II, [let () = ...]).
fn init_extract_env_1() -> Unit {
  register_language(Ocaml, ocaml_descr)
  register_language(Haskell, haskell_descr)
  register_language(Scheme, scheme_descr)
  register_language(JSON, json_descr)
}

///|
/// [set_extraction_language l]: fails if the language is not registered.
pub fn set_extraction_language(l : Lang) -> Unit raise {
  if !is_registered_language(l) {
    @lib.user_err(
      @lib.str("Unknown extraction language ") +
      @lib.str(lang_name(l)) +
      @lib.str(" (is the plugin providing it loaded?)."),
    )
  }
  extraction_language(l)
}

// From a filename string "foo.ml" or "foo", builds "foo.ml" and "foo.mli"
// Works similarly for the other languages.

///|
/// [default_id]
let default_id : String = "Main"

///|
/// [Filename.chop_suffix f suff] ([f] ends with [suff]).
fn xenv_chop_suffix(f : String, suff : String) -> String {
  f.clamped_view(start=0, end=f.length() - suff.length()).to_owned()
}

///|
/// [mono_filename f]
fn mono_filename(f : String?) -> (String?, String?, String) raise {
  let d = descr()
  match f {
    None => (None, None, default_id)
    Some(f) => {
      let f = if @boot.Filename::check_suffix(f, d.file_suffix) {
        xenv_chop_suffix(f, d.file_suffix)
      } else {
        f
      }
      let id = (d.id_of_filename)(@boot.Filename::basename(f))
      let f = if @boot.Filename::is_relative(f) {
        @boot.Filename::concat(output_directory(), f)
      } else {
        f
      }
      (Some(f + d.file_suffix), d.sig_suffix.map(s => f + s), id)
    }
  }
}

///|
/// [module_filename table mp]: builds a suitable filename from a module
/// id.
fn module_filename(
  table : State,
  mp : @kernel.DirPath,
) -> (String?, String?, String) raise {
  let f = file_of_modfile(table.get_table(), mp)
  let id = f
  let f = @boot.Filename::concat(output_directory(), f)
  let d = descr()
  let fimpl_base = (d.file_naming)(table, mp) + d.file_suffix
  let fimpl = @boot.Filename::concat(output_directory(), fimpl_base)
  (Some(fimpl), d.sig_suffix.map(s => f + s), id)
}

///|
/// [print_one_decl table struc mp decl]: extraction of one decl to
/// stdout (used by the Relation Extraction plugin).
pub fn print_one_decl(
  table : State,
  struc : MlStructure,
  mp : @kernel.ModPath,
  decl : MlDecl,
) -> @lib.Pp raise {
  let d = descr()
  table.reset()
  let table = table.set_phase(Pre)
  ignore((d.pp_struct)(table, struc))
  let table = table.set_phase(Impl)
  let ans = table.with_visibility(mp, @list.List([]), table => {
    (d.pp_decl)(table, decl)
  })
  @lib.v(0, ans)
}

// Extraction of a ml struct to a file.

///|
/// While [Extraction TestCompile] runs, the files written by extraction
/// (see the header).
let xenv_memory_files : Ref[Map[String, StringBuilder]?] = Ref(None)

///|
/// [open_out f]
fn xenv_open_out(f : String) -> @vernac.OutChannel raise {
  match xenv_memory_files.val {
    Some(files) => {
      let buf = StringBuilder()
      files[f] = buf
      @vernac.OutChannel::of_buffer(buf)
    }
    None => @vernac.system_open_out(f, truncate=true)
  }
}

///|
/// [formatter buf dry file]: for Recursive Extraction, writing directly on
/// stdout won't work with rocqide, we use a buffer instead.
fn xenv_formatter(
  buf : StringBuilder,
  dry : Bool,
  file : @vernac.OutChannel?,
) -> @vernac.Formatter {
  let ft = if dry {
    @vernac.Formatter::make(_ => (), () => ())
  } else {
    match file {
      Some(f) => @vernac.with_output_to(f)
      None =>
        @vernac.Formatter::of_out_channel(@vernac.OutChannel::of_buffer(buf))
    }
  }
  // XXX: Fixme, this shouldn't depend on Topfmt
  // We never want to see ellipsis ... in extracted code
  ft.set_max_boxes(0x7fffffff) // [max_int]
  // We reuse the width information given via "Set Printing Width"
  match @vernac.get_margin() {
    None => ()
    Some(i) => {
      ft.set_margin(i)
      ft.set_max_indent(i - 10)
    }
  }
  // note: max_indent should be < margin above, otherwise it's ignored
  ft
}

///|
/// [get_comment ()]
fn get_comment() -> @lib.Pp? {
  let s = file_comment()
  if s.is_empty() {
    None
  } else {
    // [Str.split (Str.regexp "[ \t\n]+") s]
    let split_comment = []
    let cur = StringBuilder()
    for c in s {
      if c == ' ' || c == '\t' || c == '\n' {
        if cur.to_string() != "" {
          split_comment.push(cur.to_string())
          cur.reset()
        }
      } else {
        cur.write_char(c)
      }
    }
    if cur.to_string() != "" {
      split_comment.push(cur.to_string())
    }
    Some(
      @lib.prlist_with_sep(
        @lib.spc,
        x => @lib.str(x),
        @list.List(split_comment),
      ),
    )
  }
}

///|
/// [pp_with ft a; pp_with ft b; Format.pp_print_flush ft ()] (see the
/// header): [b] is computed after [a] is printed upstream.
fn xenv_print_two(
  ft : @vernac.Formatter,
  a : @lib.Pp,
  b : () -> @lib.Pp raise,
) -> Unit raise {
  let b = {
    errdefer ft.print_flush(a)
    b()
  }
  ft.print_flush(a + b)
}

///|
/// [print_structure_to_file table (fn, si, mo) dry struc]
fn print_structure_to_file(
  table : State,
  files : (String?, String?, String),
  dry : Bool,
  struc : MlStructure,
) -> Unit raise {
  let (fn_, si, mo) = files
  let buf = StringBuilder()
  let d = descr()
  table.reset()
  let unsafe_needs = {
    mldummy: struct_ast_search(isMLdummy, struc),
    tdummy: struct_type_search(isTdummy, struc),
    tunknown: struct_type_search(t => t is Tunknown, struc),
    magic: if !(lang() is Haskell) {
      false
    } else {
      struct_ast_search(a => a is MLmagic(_), struc)
    },
  }
  // First, a dry run, for computing objects to rename or duplicate
  let table = table.set_phase(Pre)
  ignore((d.pp_struct)(table, struc))
  let opened = opened_libraries(table)
  // Print the implementation
  let cout = if dry {
    None
  } else {
    match fn_ {
      Some(f) => Some(xenv_open_out(f))
      None => None
    }
  }
  let ft = xenv_formatter(buf, dry, cout)
  let comment = get_comment()
  {
    errdefer {
      ft.flush()
      if cout is Some(c) {
        (c.close)()
      }
    }
    // The real printing of the implementation
    let table = table.set_phase(Impl)
    xenv_print_two(ft, (d.preamble)(table, mo, comment, opened, unsafe_needs), () => {
      (d.pp_struct)(table, struc)
    })
  }
  if cout is Some(c) {
    (c.close)()
  }
  if !dry {
    if fn_ is Some(f) {
      info_file(f)
    }
  }
  // Now, let's print the signature
  match (if dry { None } else { si }) {
    Some(si) => {
      let cout = xenv_open_out(si)
      let ft = xenv_formatter(buf, false, Some(cout))
      {
        errdefer {
          ft.flush()
          (cout.close)()
        }
        let table = table.set_phase(Intf)
        xenv_print_two(
          ft,
          (d.sig_preamble)(table, mo, comment, opened, unsafe_needs),
          () => (d.pp_sig)(table, signature_of_structure(struc)),
        )
      }
      (cout.close)()
      info_file(si)
    }
    None => ()
  }
  // Print the buffer content via Rocq standard formatter (ok with rocqide).
  if buf.to_string().length() != 0 {
    @lib.Feedback::msg_notice(@lib.str(buf.to_string()))
  }
}

// Part III: the actual extraction commands

///|
/// [init ?(inner=false) ~modular ~library ()]
fn xenv_init(
  inner~ : Bool = false,
  modular~ : Bool,
  library~ : Bool,
) -> State raise {
  if !inner {
    check_inside_section()
  }
  let d = descr()
  let state = State::make(modular~, library~, keywords=d.keywords)
  if modular && !d.modular {
    error_not_modular(lang())
  }
  state
}

///|
/// [warns table]
fn warns(table : State) -> Unit raise {
  let table = table.get_table()
  warning_opaques(table, access_opaque())
  warning_axioms(table)
}

///|
/// The result of [locate_ref]: [Left] references (all the sort
/// polymorphic instantiations of a global reference), or [Right] a module.
priv enum XenvLocated {
  Left(@list.List[Global])
  Right(@kernel.ModPath)
}

///|
/// [locate_ref qid]: for a qualid, let's retrieve whether it corresponds
/// to a module or globref. If both, Warn the user and return the module.
fn locate_ref(qid : @library.Qualid) -> XenvLocated raise {
  let mpo = Some(@library.Nametab::locate_module(qid)) catch {
    @clib.NotFound => None
    e => raise e
  }
  let ro = try {
    let gr = @interp.global_with_alias(qid)
    let inst = @library.Global::env().universes_of_global(gr)
    Some(InfvInst::generate(inst).map(inst => { glob: gr, inst, }))
  } catch {
    e =>
      match @lib.Loc::strip(e) {
        @library.GlobalizationError(_) | @lib.UserError(_) => None
        _ => raise e
      }
  }
  match (mpo, ro) {
    (None, None) => @library.Nametab::error_global_not_found(qid)
    (None, Some(r)) => Left(r)
    (Some(mp), None) => Right(mp)
    (Some(mp), Some(r)) => {
      let glob = match r {
        More(g, ..) => g.glob
        Empty => raise Failure("hd")
      }
      warning_ambiguous_name(loc?=qid.loc, (qid, mp, glob))
      Right(mp)
    }
  }
}

///|
/// [locate_refs l]
fn locate_refs(
  l : @list.List[@library.Qualid],
) -> (@list.List[Global], @list.List[@kernel.ModPath]) raise {
  // [List.partition_map locate_ref l] (left to right)
  let refs = []
  let mods = []
  for q in l {
    match locate_ref(q) {
      Left(r) => refs.push(r)
      Right(mp) => mods.push(mp)
    }
  }
  let mut flat = @list.List([])
  for i = refs.length() - 1; i >= 0; i = i - 1 {
    flat = refs[i].concat(flat)
  }
  (flat, @list.List(mods))
}

///|
/// [full_extr opaque_access f (refs, mps)]: recursive extraction in the
/// Rocq toplevel. The vernacular command is [Recursive Extraction]
/// [qualid1] ... [qualidn]. Also used when extracting to a file with the
/// command: [Extraction "file"] [qualid1] ... [qualidn].
fn full_extr(
  opaque_access : @library.IndirectAccessor,
  f : String?,
  refs_mps : (@list.List[Global], @list.List[@kernel.ModPath]),
) -> Unit raise {
  let (refs, mps) = refs_mps
  let table = xenv_init(modular=false, library=false)
  for mp in mps {
    if is_modfile(mp) {
      error_MPfile_as_mod(mp, true)
    }
  }
  let struc = optimize_struct(
    table,
    (refs, mps),
    mono_environment(table, opaque_access~, refs, mps),
  )
  warns(table)
  print_structure_to_file(table, mono_filename(f), false, struc)
}

///|
/// [full_extraction ~opaque_access f lr]
pub fn full_extraction(
  opaque_access~ : @library.IndirectAccessor,
  f : String?,
  lr : @list.List[@library.Qualid],
) -> Unit raise {
  full_extr(opaque_access, f, locate_refs(lr))
}

///|
/// [separate_extraction ~opaque_access lr]: separate extraction is
/// similar to recursive extraction, with the output decomposed in many
/// files, one per Rocq .v file.
pub fn separate_extraction(
  opaque_access~ : @library.IndirectAccessor,
  lr : @list.List[@library.Qualid],
) -> Unit raise {
  let table = xenv_init(modular=true, library=false)
  let (refs, mps) = locate_refs(lr)
  let struc = optimize_struct(
    table,
    (refs, mps),
    mono_environment(table, opaque_access~, refs, mps),
  )
  for e in struc {
    match e {
      (MPfile(_), _) => ()
      (MPdot(_) | MPbound(_), _) =>
        @lib.user_err(
          @lib.str("Separate Extraction from inside a module is not supported."),
        )
    }
  }
  warns(table)
  for e in struc {
    match e {
      (MPfile(dir), _) =>
        print_structure_to_file(
          table,
          module_filename(table, dir),
          false,
          @list.List([e]),
        )
      (MPdot(_) | MPbound(_), _) =>
        abort("Extract_env.separate_extraction: assert false")
    }
  }
}

///|
/// [simple_extraction ~opaque_access r]: simple extraction in the Rocq
/// toplevel. The vernacular command is [Extraction] [qualid].
pub fn simple_extraction(
  opaque_access~ : @library.IndirectAccessor,
  r : @library.Qualid,
) -> Unit raise {
  match locate_ref(r) {
    Right(mp) =>
      full_extr(opaque_access, None, (@list.List([]), @list.List([mp])))
    Left(More(r, ..)) => {
      // locate_ref returns all sort poly instantiations, should we extract all or just the Type one?
      // (currently just the Type one)
      let table = xenv_init(modular=false, library=false)
      let struc = optimize_struct(
        table,
        (@list.List([r]), @list.List([])),
        mono_environment(table, opaque_access~, @list.List([r]), @list.List([])),
      )
      let d = get_decl_in_structure(r, struc)
      warns(table)
      let flag = if is_custom(r) {
        @lib.str("(** User defined extraction *)") + fnl()
      } else {
        @lib.mt()
      }
      let ans = flag + print_one_decl(table, struc, modpath_of_r(r), d)
      @lib.Feedback::msg_notice(ans)
    }
    Left(Empty) => abort("Extract_env.simple_extraction: assert false")
  }
}

///|
/// [extraction_library ~opaque_access is_rec m]: (Recursive) Extraction of
/// a library. The vernacular command is [(Recursive) Extraction Library]
/// [M].
pub fn extraction_library(
  opaque_access~ : @library.IndirectAccessor,
  is_rec : Bool,
  m : @lib.CAst[String],
) -> Unit raise {
  let loc = m.loc
  let table = xenv_init(modular=true, library=true)
  let dir_m = {
    // XXX WTF is going on here?
    let q = @library.qualid_of_ident(m.v)
    @library.Nametab::full_name_module(q) catch {
      @clib.NotFound => error_unknown_module(loc?, q)
      e => raise e
    }
  }
  let dir_m = @library.dirpath_of_path(dir_m)
  let venv = XenvVisit::make()
  venv.add_mp_all(MPfile(dir_m))
  let env = @library.Global::env()
  let l = environment_until(Some(dir_m)).rev()
  // [List.fold_left select [] l]
  let mut struc = @list.List([])
  for e in l {
    let (mp, s) = e
    if venv.needed_mp(mp) {
      struc = struc.prepend(
        (
          mp,
          extract_structure(table, opaque_access, venv, env, mp, all=true, s),
        ),
      )
    }
  }
  let struc = optimize_struct(table, (@list.List([]), @list.List([])), struc)
  warns(table)
  for e in struc {
    match e {
      (MPfile(dir), _) => {
        let dry = !is_rec && !(dir == dir_m)
        print_structure_to_file(
          table,
          module_filename(table, dir),
          dry,
          @list.List([e]),
        )
      }
      _ => abort("Extract_env.extraction_library: assert false")
    }
  }
}

///|
/// The counter of the names of [Filename.temp_file "testextraction"
/// ".ml"] (see the header).
let xenv_temp_counter : Ref[Int32] = Ref(0)

///|
/// [Filename.temp_file prefix suffix] (see the header: no file is created).
fn xenv_temp_file(prefix : String, suffix : String) -> String {
  let dir = match @env.get_env_var("TMPDIR") {
    Some(d) if d != "" => d
    _ => "/tmp"
  }
  xenv_temp_counter.val += 1
  @boot.Filename::concat(
    dir,
    prefix + xenv_temp_counter.val.to_string() + suffix,
  )
}

///|
/// The warning replacing the compilation of [Extraction TestCompile] (see
/// the header).
let warn_extraction_test_compile_skipped : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="extraction-test-compile-skipped",
  category=@lib.CoreCategories::extraction(),
  _ => {
    @lib.strbrk(
      "The code was extracted but not compiled: running ocamlfind is not supported.",
    )
  },
)

///|
/// [extract_and_compile ~opaque_access l]: for the test-suite, extraction
/// to a temporary file + ocamlc on it (see the header: the compilation is
/// not run).
pub fn extract_and_compile(
  opaque_access~ : @library.IndirectAccessor,
  l : @list.List[@library.Qualid],
) -> Unit raise {
  if !(lang() is Ocaml) {
    @lib.user_err(@lib.str("This command only works with OCaml extraction"))
  }
  let f = xenv_temp_file("testextraction", ".ml")
  let saved = xenv_memory_files.val
  xenv_memory_files.val = Some({})
  defer {
    xenv_memory_files.val = saved
  }
  full_extraction(opaque_access~, Some(f), l)
  // [compile f]: not available (see the header)
  warn_extraction_test_compile_skipped.warn(())
}

///|
/// [show_extraction ~pstate]: show the extraction of the current ongoing
/// proof.
pub fn show_extraction(pstate~ : @vernac.DeclareProof) -> Unit raise {
  let table = xenv_init(inner=true, modular=false, library=false)
  let prf = pstate.get()
  let (sigma, env) = pstate.get_current_context()
  let trms = prf.partial_proof()
  let extr_term = (t : @kernel.Constr) => {
    // FIXME: substitute relevances with ground ones
    let (ast, ty) = extract_constr(table, env, sigma, t)
    let mp = @library.Lib::current_mp()
    let l = pstate.get_name()
    let fake_ref = {
      glob: @kernel.GlobRef::ConstRef(@kernel.KerPair::make2(mp, l)),
      inst: InfvInst::empty(),
    }
    let decl = Dterm(fake_ref, ast, ty)
    print_one_decl(table, @list.List([]), mp, decl)
  }
  let pps = []
  for t in trms {
    pps.push(extr_term(t))
  }
  @lib.Feedback::msg_notice(
    @lib.prlist_with_sep(@lib.fnl, x => x, @list.List(pps)),
  )
}
