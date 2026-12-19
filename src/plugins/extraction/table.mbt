// Port of plugins/extraction/table.ml (+ table.mli), first part: the
// utilities on module paths and global references, the main table of an
// extraction run, the printing of names, and the warnings and errors (the
// options, summaries, library objects and commands are in
// table_part2.mbt).
//
// Deviations:
// - Types. [Table.t] (a [table ref]) is the struct [Table] with a mutable
//   private record; [Refset'] / [Refmap'] are sorted sets / maps of
//   [Global] ([Compare] = [GlobOrd.compare], miniml.mbt); [InfvMap] is a
//   sorted map keyed by [InfvInst] ([InfvMap.choose] is the minimal
//   binding, as OCaml's [Map.choose]); [Cmap] / [Mindmap] /
//   [KerName.Set] / [GlobRef.Set] / [GlobRef.Map] are sorted maps / sets
//   with the HMap orders of src/kernel (see PORTING.md, "Orders"), and
//   [GlobRef.Set.elements] / [GlobRef.Map.bindings] (printed by the
//   warnings) return the REVERSE of their order, as HMap does.
//   [Id.Set.elements] (printed by [print_extraction_blacklist]) uses
//   [@kernel.id_set_elements] (OCaml's order).
// - [DirPath.repr] is innermost-first in OCaml and [DirPath.ids]
//   outermost-first here: [List.hd (DirPath.repr dp)] is the LAST
//   identifier of [dp.ids].
// - [Id.of_string] checks the validity of identifiers built from user
//   strings ([Extraction Blacklist], table_part2.mbt) and raises its
//   [UserError]; the identifiers [safe_basename_of_globref_gen] and
//   [string_of_modfile] build from valid identifiers (a label followed by
//   ["_"] and numbers, a capitalised library name) cannot fail the check
//   and are not checked.
// - Errors. The [err]/[error_*] functions are [fn[T] ... -> T raise]
//   (OCaml's ['a]). [Not_found] raised by [Nametab] is [@clib.NotFound]
//   (caught where OCaml catches it, propagated otherwise, as by
//   [pr_long_mp] in [error_module_clash]); the [Not_found] of the table
//   lookups is [None]. [assert false] aborts. [failwith] is
//   [raise Failure(..)]. The array accesses of
//   [safe_basename_of_globref_gen] (an [Invalid_argument] upstream for an
//   index out of the packets of the recorded inductive) abort: the
//   reference is one of the recorded inductive. The printers of
//   [warning_ambiguous_name] (a warning printer cannot raise here) abort
//   when [Nametab.path_of_module] / [path_of_global] raise [Not_found]:
//   the module and the object were just located by [Nametab] (it is only
//   emitted by Extract_env's [locate_ref]).
// - [extraction_current_mp] raises the errors of
//   [Safe_typing.flatten_env] (so do [is_toplevel], [at_toplevel],
//   [mp_length], [check_loaded_modfile]).
// - [List.nth] in [msg_of_implicit] raises [Failure("nth")] /
//   [@clib.InvalidArgument("List.nth")] as OCaml's; [Term.decompose_prod]
//   is a private helper.
// - [String.capitalize_ascii] / [uncapitalize_ascii] are the private
//   helpers [tbl_capitalize_ascii] / [tbl_uncapitalize_ascii].

// Sets and maps for [global_reference] that use the "user" [kernel_name]
// instead of the canonical one: [Refset'] and [Refmap'] are
// [@sorted_set.SortedSet[Global]] and [@sorted_map.SortedMap[Global, _]].

///|
/// [String.capitalize_ascii]
fn tbl_capitalize_ascii(s : String) -> String {
  let buf = StringBuilder()
  let mut first = true
  for c in s {
    if first && c >= 'a' && c <= 'z' {
      buf.write_char(Int32::unsafe_to_char(c.to_int() - 32))
    } else {
      buf.write_char(c)
    }
    first = false
  }
  buf.to_string()
}

///|
/// [String.uncapitalize_ascii]
fn tbl_uncapitalize_ascii(s : String) -> String {
  let buf = StringBuilder()
  let mut first = true
  for c in s {
    if first && c >= 'A' && c <= 'Z' {
      buf.write_char(Int32::unsafe_to_char(c.to_int() + 32))
    } else {
      buf.write_char(c)
    }
    first = false
  }
  buf.to_string()
}

///|
/// [List.hd (DirPath.repr dp)]: the innermost identifier of [dp].
fn tbl_dirpath_hd(dp : @kernel.DirPath) -> String {
  let ids = dp.ids
  if ids.length() == 0 {
    abort("List.hd: empty DirPath")
  }
  ids[ids.length() - 1]
}

///|
/// [List.nth l n] (OCaml's exceptions).
fn[A] tbl_list_nth(l : @list.List[A], n : Int32) -> A raise {
  if n < 0 {
    raise @clib.InvalidArgument("List.nth")
  }
  match l.nth(n) {
    Some(x) => x
    None => raise Failure("nth")
  }
}

// Utilities about [module_path] and [kernel_names] and [global_reference]

///|
/// [occur_kn_in_ref kn r]
pub fn occur_kn_in_ref(kn : @kernel.MutInd, r : Global) -> Bool {
  match r.glob {
    IndRef(ind) => kn.user_equal(ind.mind)
    ConstructRef(c) => kn.user_equal(c.ind.mind)
    ConstRef(_) | VarRef(_) => false
  }
}

///|
/// [repr_of_r r]: the "canonical" name used for declaring a name.
pub fn repr_of_r(r : Global) -> @kernel.KerName {
  match r.glob {
    ConstRef(kn) => kn.user
    IndRef(ind) => ind.mind.user
    ConstructRef(c) => c.ind.mind.user
    VarRef(v) => @library.Lib::make_kn(v)
  }
}

///|
/// [modpath_of_r r]
pub fn modpath_of_r(r : Global) -> @kernel.ModPath {
  repr_of_r(r).modpath
}

///|
/// [label_of_r r]
pub fn label_of_r(r : Global) -> String {
  repr_of_r(r).label
}

///|
/// [base_mp mp]
pub fn base_mp(mp : @kernel.ModPath) -> @kernel.ModPath {
  match mp {
    MPdot(mp, _) => base_mp(mp)
    mp => mp
  }
}

///|
/// [is_modfile mp]
pub fn is_modfile(mp : @kernel.ModPath) -> Bool {
  mp is MPfile(_)
}

///|
/// [raw_string_of_modfile]
fn raw_string_of_modfile(mp : @kernel.ModPath) -> String {
  match mp {
    MPfile(f) => tbl_capitalize_ascii(tbl_dirpath_hd(f))
    _ => abort("raw_string_of_modfile: assert false")
  }
}

///|
/// [extraction_current_mp ()]
fn extraction_current_mp() -> @kernel.ModPath raise {
  @kernel.flatten_env(@library.Global::safe_env()).0
}

///|
/// [is_toplevel mp]
pub fn is_toplevel(mp : @kernel.ModPath) -> Bool raise {
  mp == extraction_current_mp()
}

///|
/// [at_toplevel mp]
pub fn at_toplevel(mp : @kernel.ModPath) -> Bool raise {
  is_modfile(mp) || is_toplevel(mp)
}

///|
/// [mp_length mp]
pub fn mp_length(mp : @kernel.ModPath) -> Int32 raise {
  let mp0 = extraction_current_mp()
  fn len(mp : @kernel.ModPath) -> Int32 {
    if mp == mp0 {
      1
    } else {
      match mp {
        MPdot(mp, _) => 1 + len(mp)
        _ => 1
      }
    }
  }

  len(mp)
}

///|
/// [prefixes_mp mp]
pub fn prefixes_mp(
  mp : @kernel.ModPath,
) -> @sorted_set.SortedSet[@kernel.ModPath] {
  match mp {
    MPdot(mp_, _) => prefixes_mp(mp_).insert(mp)
    _ => @sorted_set.SortedSet::singleton(mp)
  }
}

///|
/// [get_nth_label_mp n mp]
pub fn get_nth_label_mp(n : Int32, mp : @kernel.ModPath) -> String raise {
  match mp {
    MPdot(mp, l) => if n == 1 { l } else { get_nth_label_mp(n - 1, mp) }
    _ => raise Failure("get_nth_label: not enough MPdot")
  }
}

///|
/// [common_prefix_from_list mp0 mpl]
pub fn common_prefix_from_list(
  mp0 : @kernel.ModPath,
  mpl : @list.List[@kernel.ModPath],
) -> @kernel.ModPath? {
  let prefixes = prefixes_mp(mp0)
  for l = mpl {
    match l {
      Empty => break None
      More(mp, tail=l) =>
        if prefixes.contains(mp) {
          break Some(mp)
        } else {
          continue l
        }
    }
  }
}

///|
/// [parse_labels2 ll mp]
fn parse_labels2(
  ll : @list.List[String],
  mp : @kernel.ModPath,
) -> (@kernel.ModPath, @list.List[String]) {
  match mp {
    MPdot(mp, l) => parse_labels2(ll.prepend(l), mp)
    mp => (mp, ll)
  }
}

///|
/// [labels_of_ref r]
pub fn labels_of_ref(r : Global) -> (@kernel.ModPath, @list.List[String]) {
  let kn = repr_of_r(r)
  parse_labels2(@list.List::singleton(kn.label), kn.modpath)
}

// The main table: constants, inductives, records, ...
//
// This table is not registered within coq save/undo mechanism since we set
// its contents at each run of Extraction.
//
// We use [constant_body] (resp. [mutual_inductive_body]) as checksum to
// ensure that the table contents aren't outdated.

///|
/// [table]
priv struct TableData {
  typedefs : @sorted_map.SortedMap[
    @kernel.Constant,
    @sorted_map.SortedMap[InfvInst, (@kernel.ConstantBody, MlType)],
  ]
  cst_types : @sorted_map.SortedMap[
    @kernel.Constant,
    @sorted_map.SortedMap[InfvInst, (@kernel.ConstantBody, MlSchema)],
  ]
  inductives : @sorted_map.SortedMap[
    @kernel.MutInd,
    @sorted_map.SortedMap[InfvInst, (@kernel.MutualInductiveBody, MlInd)],
  ]
  inductive_kinds : @sorted_map.SortedMap[
    @kernel.MutInd,
    @sorted_map.SortedMap[InfvInst, InductiveKind],
  ]
  // recursors: we can use the equivalence between canonical and user
  // constant names.
  recursors : @sorted_set.SortedSet[@kernel.KerName]
  // projs: working modulo name equivalence is ok
  projs : @sorted_set.SortedSet[@kernel.GlobRef]
  info_axioms : @sorted_set.SortedSet[@kernel.GlobRef]
  log_axioms : @sorted_set.SortedSet[@kernel.GlobRef]
  symbols : @sorted_map.SortedMap[@kernel.GlobRef, @list.List[String]]
  opaques : @sorted_set.SortedSet[@kernel.GlobRef]
  modfile_ids : @sorted_set.SortedSet[String]
  modfile_mps : @sorted_map.SortedMap[@kernel.DirPath, String]
}

///|
/// [Table.t]: the table of an extraction run.
struct Table {
  mut table : TableData
}

///|
/// [empty_table]
fn tbl_empty_table() -> TableData {
  {
    typedefs: @sorted_map.SortedMap::empty(),
    cst_types: @sorted_map.SortedMap::empty(),
    inductives: @sorted_map.SortedMap::empty(),
    inductive_kinds: @sorted_map.SortedMap::empty(),
    recursors: @sorted_set.SortedSet::empty(),
    projs: @sorted_set.SortedSet::empty(),
    info_axioms: @sorted_set.SortedSet::empty(),
    log_axioms: @sorted_set.SortedSet::empty(),
    symbols: @sorted_map.SortedMap::empty(),
    opaques: @sorted_set.SortedSet::empty(),
    modfile_ids: @sorted_set.SortedSet::empty(),
    modfile_mps: @sorted_map.SortedMap::empty(),
  }
}

///|
/// [make_table ()]
pub fn make_table() -> Table {
  { table: { ..tbl_empty_table(), modfile_ids: blacklist_table.val, }, }
}

///|
/// The [upd] function of the [add_*] functions.
fn[V] tbl_infv_upd(
  inst : InfvInst,
  v : V,
) -> (@sorted_map.SortedMap[InfvInst, V]?) -> @sorted_map.SortedMap[InfvInst, V]? {
  fn(m) {
    match m {
      None => Some(@sorted_map.SortedMap::singleton(inst, v))
      Some(map) => Some(map.insert(inst, v))
    }
  }
}

///|
/// [add_typedef table kn inst cb t]
pub fn add_typedef(
  table : Table,
  kn : @kernel.Constant,
  inst : InfvInst,
  cb : @kernel.ConstantBody,
  t : MlType,
) -> Unit {
  table.table = {
    ..table.table,
    typedefs: table.table.typedefs.update(kn, tbl_infv_upd(inst, (cb, t))),
  }
}

///|
/// [lookup_typedef table kn inst cb]
pub fn lookup_typedef(
  table : Table,
  kn : @kernel.Constant,
  inst : InfvInst,
  cb : @kernel.ConstantBody,
) -> MlType? {
  match table.table.typedefs.get(kn) {
    None => None
    Some(m) =>
      match m.get(inst) {
        None => None
        Some((cb0, t)) => if physical_equal(cb0, cb) { Some(t) } else { None }
      }
  }
}

///|
/// [add_cst_type table kn inst cb s]
pub fn add_cst_type(
  table : Table,
  kn : @kernel.Constant,
  inst : InfvInst,
  cb : @kernel.ConstantBody,
  s : MlSchema,
) -> Unit {
  table.table = {
    ..table.table,
    cst_types: table.table.cst_types.update(kn, tbl_infv_upd(inst, (cb, s))),
  }
}

///|
/// [lookup_cst_type table kn inst cb]
pub fn lookup_cst_type(
  table : Table,
  kn : @kernel.Constant,
  inst : InfvInst,
  cb : @kernel.ConstantBody,
) -> MlSchema? {
  match table.table.cst_types.get(kn) {
    None => None
    Some(m) =>
      match m.get(inst) {
        None => None
        Some((cb0, s)) => if physical_equal(cb0, cb) { Some(s) } else { None }
      }
  }
}

///|
/// [add_ind table kn inst mib ml_ind]
pub fn add_ind(
  table : Table,
  kn : @kernel.Constant,
  inst : InfvInst,
  mib : @kernel.MutualInductiveBody,
  ml_ind : MlInd,
) -> Unit {
  table.table = {
    ..table.table,
    inductives: table.table.inductives.update(
      kn,
      tbl_infv_upd(inst, (mib, ml_ind)),
    ),
  }
}

///|
/// [lookup_ind table kn inst mib]
pub fn lookup_ind(
  table : Table,
  kn : @kernel.Constant,
  inst : InfvInst,
  mib : @kernel.MutualInductiveBody,
) -> MlInd? {
  match table.table.inductives.get(kn) {
    None => None
    Some(m) =>
      match m.get(inst) {
        None => None
        Some((mib0, ml_ind)) =>
          if physical_equal(mib, mib0) {
            Some(ml_ind)
          } else {
            None
          }
      }
  }
}

///|
/// [add_inductive_kind table kn inst k]
pub fn add_inductive_kind(
  table : Table,
  kn : @kernel.Constant,
  inst : InfvInst,
  k : InductiveKind,
) -> Unit {
  table.table = {
    ..table.table,
    inductive_kinds: table.table.inductive_kinds.update(
      kn,
      tbl_infv_upd(inst, k),
    ),
  }
}

///|
/// The mutual inductive of an inductive or constructor reference
/// ([assert false] otherwise).
fn tbl_mind_of_ind_ref(r : Global) -> @kernel.MutInd {
  match r.glob {
    ConstructRef(c) => c.ind.mind
    IndRef(ind) => ind.mind
    _ => abort("Table: assert false (not an inductive reference)")
  }
}

///|
/// [is_coinductive table r]
pub fn is_coinductive(table : Table, r : Global) -> Bool {
  let kn = tbl_mind_of_ind_ref(r)
  match table.table.inductive_kinds.get(kn) {
    None => false
    Some(m) =>
      match m.get(r.inst) {
        None => false
        Some(k) => k is Coinductive
      }
  }
}

///|
/// [is_coinductive_type table t]
pub fn is_coinductive_type(table : Table, t : MlType) -> Bool {
  match t {
    Tglob(r, _) => is_coinductive(table, r)
    _ => false
  }
}

///|
/// [get_record_fields table r]: what are the fields of a record (empty for
/// a non-record).
pub fn get_record_fields(table : Table, r : Global) -> @list.List[Global?] {
  let kn = tbl_mind_of_ind_ref(r)
  match table.table.inductive_kinds.get(kn) {
    None => @list.List([])
    Some(m) =>
      match m.get(r.inst) {
        Some(Record(f)) => f
        _ => @list.List([])
      }
  }
}

///|
/// [record_fields_of_type table t]
pub fn record_fields_of_type(table : Table, t : MlType) -> @list.List[Global?] {
  match t {
    Tglob(r, _) => get_record_fields(table, r)
    _ => @list.List([])
  }
}

///|
/// [add_recursors table env ind]
pub fn add_recursors(
  table : Table,
  env : @kernel.Env,
  ind : @kernel.MutInd,
) -> Unit {
  let kn = ind.canonical
  let mk_kn = (id : String) => @kernel.KerName::make(kn.modpath, id)
  let mib = env.lookup_mind(ind)
  for mip in mib.mind_packets {
    let id = mip.mind_typename
    let kn_rec = mk_kn(@engine.add_suffix(id, "_rec"))
    let kn_rect = mk_kn(@engine.add_suffix(id, "_rect"))
    table.table = {
      ..table.table,
      recursors: table.table.recursors.insert(kn_rect).insert(kn_rec),
    }
  }
}

///|
/// [is_recursor table r]
pub fn is_recursor(table : Table, r : Global) -> Bool {
  match r.glob {
    ConstRef(c) => table.table.recursors.contains(c.canonical)
    _ => false
  }
}

///|
/// [add_projection table n kn ip]
pub fn add_projection(
  table : Table,
  _n : Int32,
  kn : @kernel.Constant,
  _ip : @kernel.Inductive,
) -> Unit {
  table.table = {
    ..table.table,
    projs: table.table.projs.insert(ConstRef(kn)),
  }
}

///|
/// [is_projection table r]
pub fn is_projection(table : Table, r : Global) -> Bool {
  table.table.projs.contains(r.glob)
}

// Table of used axioms

///|
/// [add_info_axiom table r]
pub fn add_info_axiom(table : Table, r : @kernel.GlobRef) -> Unit {
  table.table = {
    ..table.table,
    info_axioms: table.table.info_axioms.insert(r),
  }
}

///|
/// [remove_info_axiom table r]
pub fn remove_info_axiom(table : Table, r : @kernel.GlobRef) -> Unit {
  table.table = {
    ..table.table,
    info_axioms: table.table.info_axioms.remove(r),
  }
}

///|
/// [add_log_axiom table r]
pub fn add_log_axiom(table : Table, r : @kernel.GlobRef) -> Unit {
  table.table = { ..table.table, log_axioms: table.table.log_axioms.insert(r), }
}

///|
/// [add_symbol table r]
pub fn add_symbol(table : Table, r : @kernel.GlobRef) -> Unit {
  table.table = {
    ..table.table,
    symbols: table.table.symbols.update(r, l => {
      match l {
        Some(l) => Some(l)
        None => Some(@list.List([]))
      }
    }),
  }
}

///|
/// [add_symbol_rule table r l]
pub fn add_symbol_rule(table : Table, r : @kernel.GlobRef, l : String) -> Unit {
  table.table = {
    ..table.table,
    symbols: table.table.symbols.update(r, lst => {
      match lst {
        Some(lst) => Some(lst.prepend(l))
        None => Some(@list.List::singleton(l))
      }
    }),
  }
}

///|
/// [add_opaque table r]
pub fn add_opaque(table : Table, r : @kernel.GlobRef) -> Unit {
  table.table = { ..table.table, opaques: table.table.opaques.insert(r), }
}

///|
/// [remove_opaque table r]
pub fn remove_opaque(table : Table, r : @kernel.GlobRef) -> Unit {
  table.table = { ..table.table, opaques: table.table.opaques.remove(r), }
}

///|
/// [GlobRef.Set.elements s] (an HMap: the reverse of the sorted order).
fn tbl_globref_set_elements(
  s : @sorted_set.SortedSet[@kernel.GlobRef],
) -> @list.List[@kernel.GlobRef] {
  s.fold(init=@list.List([]), (acc, x) => acc.prepend(x))
}

// Extraction modes: modular or monolithic, library or minimal ?
//
// Nota:
//  - Recursive Extraction : monolithic, minimal
//  - Separate Extraction : modular, minimal
//  - Extraction Library : modular, library

// Printing.
//
// The following functions work even on objects not in [Global.env ()].
// Warning: for inductive objects, this only works if an
// [extract_inductive] have been done earlier, otherwise we can only ask
// the Nametab about currently visible objects.

///|
/// [safe_basename_of_globref_gen table r]
fn safe_basename_of_globref_gen(table : Table?, r : @kernel.GlobRef) -> String {
  let last_chance = (
    r : @kernel.GlobRef,
    kn : @kernel.MutInd,
    pos : Array[Int32],
  ) => {
    @library.Nametab::basename_of_global(r) catch {
      @clib.NotFound => {
        let id = kn.label
        id + "_" + pos.map(i => i.to_string()).join("_")
      }
    }
  }
  // [unsafe_lookup_ind table kn]; [None] for [Not_found]
  let unsafe_lookup_ind = (table : Table, kn : @kernel.MutInd) => {
    match table.table.inductives.get(kn) {
      None => None
      Some(m) => {
        let mut res = None
        for _, v in m {
          res = Some(v.1)
          break
        }
        res
      }
    }
  }
  match r {
    ConstRef(kn) => kn.label
    IndRef({ mind: kn, idx: 0, }) => kn.label
    IndRef({ mind: kn, idx: i, }) =>
      match table {
        None => last_chance(r, kn, [i])
        Some(table) =>
          match unsafe_lookup_ind(table, kn) {
            Some(ind) => ind.ind_packets[i].ip_typename
            None => last_chance(r, kn, [i])
          }
      }
    ConstructRef({ ind: { mind: kn, idx: i, }, idx: j, }) =>
      match table {
        None => last_chance(r, kn, [i, j])
        Some(table) =>
          match unsafe_lookup_ind(table, kn) {
            Some(ind) => ind.ind_packets[i].ip_consnames[j - 1]
            None => last_chance(r, kn, [i])
          }
      }
    VarRef(v) => v
  }
}

///|
/// [safe_basename_of_global table r]
pub fn safe_basename_of_global(table : Table, r : Global) -> String {
  safe_basename_of_globref_gen(Some(table), r.glob)
}

///|
/// [string_of_globref r]
fn string_of_globref(r : @kernel.GlobRef) -> String {
  @library.string_of_qualid(
    @library.Nametab::shortest_qualid_of_global(
      @sorted_set.SortedSet::empty(),
      r,
    ),
  ) catch {
    @clib.NotFound => safe_basename_of_globref_gen(None, r)
  }
}

///|
/// [safe_pr_globref r]
fn safe_pr_globref(r : @kernel.GlobRef) -> @lib.Pp {
  @lib.str(string_of_globref(r))
}

///|
/// [safe_pr_global r]
fn safe_pr_global(r : Global) -> @lib.Pp {
  safe_pr_globref(r.glob)
}

///|
/// [safe_pr_long_global r]: idem, but with qualification, and only for
/// constants.
fn safe_pr_long_global(r : Global) -> @lib.Pp {
  @printing.pr_global(r.glob) catch {
    @clib.NotFound =>
      match r.glob {
        ConstRef(kn) => {
          let mp = kn.modpath
          let l = kn.label
          @lib.str(mp.to_string() + "." + l)
        }
        _ => abort("safe_pr_long_global: assert false")
      }
  }
}

///|
/// [pr_long_mp mp]
fn pr_long_mp(mp : @kernel.ModPath) -> @lib.Pp raise @clib.NotFound {
  let sp = @library.Nametab::path_of_module(mp)
  @library.pr_path(sp)
}

///|
/// [pr_long_global ref]
fn pr_long_global(ref_ : @kernel.GlobRef) -> @lib.Pp raise @clib.NotFound {
  @library.pr_path(@library.Nametab::path_of_global(ref_))
}

// Warning and Error messages.

///|
/// [err ?loc s]
fn[T] err(loc? : @lib.Loc, s : @lib.Pp) -> T raise @lib.UserError {
  @lib.user_err(loc?, s)
}

///|
/// [warn_extraction_axiom_to_realize]
let warn_extraction_axiom_to_realize : @lib.WarnMsg[@list.List[@kernel.GlobRef]] = @lib.CWarnings::create(
  name="extraction-axiom-to-realize",
  category=@lib.CoreCategories::extraction(),
  axioms => {
    let s = if axioms.length() == 1 { "axiom" } else { "axioms" }
    @lib.strbrk(
      "The following " + s + " must be realized in the extracted code:",
    ) +
    @lib.hov(
      1,
      @lib.spc() + @lib.prlist_with_sep(@lib.spc, safe_pr_globref, axioms),
    ) +
    @lib.str(".") +
    @lib.fnl()
  },
)

///|
/// [warn_extraction_logical_axiom]
let warn_extraction_logical_axiom : @lib.WarnMsg[@list.List[@kernel.GlobRef]] = @lib.CWarnings::create(
  name="extraction-logical-axiom",
  category=@lib.CoreCategories::extraction(),
  axioms => {
    let s = if axioms.length() == 1 { "axiom was" } else { "axioms were" }
    @lib.strbrk("The following logical " + s + " encountered:") +
    @lib.hov(
      1,
      @lib.spc() +
      @lib.prlist_with_sep(@lib.spc, safe_pr_globref, axioms) +
      @lib.str(".\n"),
    ) +
    @lib.strbrk(
      "Having invalid logical axiom in the environment when extracting",
    ) +
    @lib.spc() +
    @lib.strbrk("may lead to incorrect or non-terminating ML terms.") +
    @lib.fnl()
  },
)

///|
/// [warn_extraction_symbols]
let warn_extraction_symbols : @lib.WarnMsg[
  @list.List[(@kernel.GlobRef, @list.List[String])],
] = @lib.CWarnings::create(
  name="extraction-symbols",
  category=@lib.CoreCategories::extraction(),
  symbols => {
    let pp_symb_with_rules = (sr : (@kernel.GlobRef, @list.List[String])) => {
      let (symb, rules) = sr
      safe_pr_globref(symb) +
      (if rules.is_empty() {
        @lib.str(" (no rules)")
      } else {
        @lib.str(":") +
        @lib.spc() +
        @lib.prlist_with_sep(@lib.spc, id => @lib.str(id), rules)
      })
    }
    @lib.strbrk("The following symbols and rules were encountered:") +
    @lib.fnl() +
    @lib.prlist_with_sep(@lib.fnl, pp_symb_with_rules, symbols) +
    @lib.fnl() +
    @lib.strbrk(
      "The symbols must be realized such that the rewrite rules apply,",
    ) +
    @lib.spc() +
    @lib.strbrk(
      "or extraction may lead to incorrect or non-terminating ML terms.",
    ) +
    @lib.fnl()
  },
)

///|
/// [warning_axioms table]
pub fn warning_axioms(table : Table) -> Unit raise {
  let info_axioms = tbl_globref_set_elements(table.table.info_axioms)
  if !info_axioms.is_empty() {
    warn_extraction_axiom_to_realize.warn(info_axioms)
  }
  let log_axioms = tbl_globref_set_elements(table.table.log_axioms)
  if !log_axioms.is_empty() {
    warn_extraction_logical_axiom.warn(log_axioms)
  }
  // [GlobRef.Map.bindings] (an HMap: the reverse of the sorted order)
  let symbols = table.table.symbols.fold(init=@list.List([]), (acc, k, v) => {
    acc.prepend((k, v))
  })
  if !symbols.is_empty() {
    warn_extraction_symbols.warn(symbols)
  }
}

///|
/// [warn_extraction_opaque_accessed]
let warn_extraction_opaque_accessed : @lib.WarnMsg[@lib.Pp] = @lib.CWarnings::create(
  name="extraction-opaque-accessed",
  category=@lib.CoreCategories::extraction(),
  lst => {
    @lib.strbrk("The extraction is currently set to bypass opacity, ") +
    @lib.strbrk("the following opaque constant bodies have been accessed :") +
    lst +
    @lib.str(".") +
    @lib.fnl()
  },
)

///|
/// [warn_extraction_opaque_as_axiom]
let warn_extraction_opaque_as_axiom : @lib.WarnMsg[@lib.Pp] = @lib.CWarnings::create(
  name="extraction-opaque-as-axiom",
  category=@lib.CoreCategories::extraction(),
  lst => {
    @lib.strbrk(
      "The extraction now honors the opacity constraints by default, ",
    ) +
    @lib.strbrk(
      "the following opaque constants have been extracted as axioms :",
    ) +
    lst +
    @lib.str(".") +
    @lib.fnl() +
    @lib.strbrk(
      "If necessary, use \"Set Extraction AccessOpaque\" to change this.",
    ) +
    @lib.fnl()
  },
)

///|
/// [warning_opaques table accessed]
pub fn warning_opaques(table : Table, accessed : Bool) -> Unit raise {
  let opaques = tbl_globref_set_elements(table.table.opaques)
  if !opaques.is_empty() {
    let lst = @lib.hov(
      1,
      @lib.spc() + @lib.prlist_with_sep(@lib.spc, safe_pr_globref, opaques),
    )
    if accessed {
      warn_extraction_opaque_accessed.warn(lst)
    } else {
      warn_extraction_opaque_as_axiom.warn(lst)
    }
  }
}

///|
/// [pr_long_mp] / [pr_long_global] in the printers of
/// [warning_ambiguous_name] (see the header).
fn tbl_ambiguous_pr(
  f : (@kernel.ModPath, @kernel.GlobRef) -> @lib.Pp raise @clib.NotFound,
  mp : @kernel.ModPath,
  r : @kernel.GlobRef,
) -> @lib.Pp {
  f(mp, r) catch {
    @clib.NotFound =>
      abort(
        "Table.warning_ambiguous_name: Not_found (the module and the object were located by Nametab)",
      )
  }
}

///|
/// [warning_ambiguous_name] (the warning)
let tbl_warning_ambiguous_name : @lib.WarnMsg[
  (@library.Qualid, @kernel.ModPath, @kernel.GlobRef),
] = @lib.CWarnings::create(
  name="extraction-ambiguous-name",
  category=@lib.CoreCategories::extraction(),
  quickfix=(loc, x) => {
    let (_, mp, r) = x
    [
      @lib.Quickfix::make(
        loc~,
        tbl_ambiguous_pr((mp, _) => pr_long_mp(mp), mp, r),
      ),
      @lib.Quickfix::make(
        loc~,
        tbl_ambiguous_pr((_, r) => pr_long_global(r), mp, r),
      ),
    ]
  },
  x => {
    let (q, mp, r) = x
    @lib.strbrk("The name ") +
    @library.pr_qualid(q) +
    @lib.strbrk(" is ambiguous, ") +
    @lib.strbrk("do you mean module ") +
    tbl_ambiguous_pr((mp, _) => pr_long_mp(mp), mp, r) +
    @lib.strbrk(" or object ") +
    tbl_ambiguous_pr((_, r) => pr_long_global(r), mp, r) +
    @lib.str(" ?") +
    @lib.fnl() +
    @lib.strbrk("First choice is assumed, for the second one please use ") +
    @lib.strbrk("fully qualified name.") +
    @lib.fnl()
  },
)

///|
/// [warning_ambiguous_name ?loc (q, mp, r)]
pub fn warning_ambiguous_name(
  loc? : @lib.Loc,
  x : (@library.Qualid, @kernel.ModPath, @kernel.GlobRef),
) -> Unit raise {
  tbl_warning_ambiguous_name.warn(x, loc?)
}

///|
/// [error_axiom_scheme ?loc r i]
pub fn[T] error_axiom_scheme(loc? : @lib.Loc, r : Global, i : Int32) -> T raise {
  err(
    loc?,
    @lib.str("The type scheme axiom ") +
    @lib.spc() +
    safe_pr_global(r) +
    @lib.spc() +
    @lib.str("needs ") +
    @lib.int(i) +
    @lib.str(" type variable(s)."),
  )
}

///|
/// [check_inside_section ()]
pub fn check_inside_section() -> Unit raise {
  if @library.Lib::sections_are_opened() {
    err(
      @lib.str("You can't do that within a section.") +
      @lib.fnl() +
      @lib.str("Close it and try again."),
    )
  }
}

///|
/// [warn_extraction_reserved_identifier]
let warn_extraction_reserved_identifier : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="extraction-reserved-identifier",
  category=@lib.CoreCategories::extraction(),
  s => {
    @lib.strbrk(
      "The identifier " +
      s +
      " contains __ which is reserved for the extraction",
    )
  },
)

///|
/// [warning_id s]
pub fn warning_id(s : String) -> Unit raise {
  warn_extraction_reserved_identifier.warn(s)
}

///|
/// [error_constant ?loc r]
pub fn[T] error_constant(loc? : @lib.Loc, r : Global) -> T raise {
  err(loc?, safe_pr_global(r) + @lib.str(" is not a constant."))
}

///|
/// [error_inductive ?loc r]
pub fn[T] error_inductive(loc? : @lib.Loc, r : Global) -> T raise {
  err(
    loc?,
    safe_pr_global(r) + @lib.spc() + @lib.str("is not an inductive type."),
  )
}

///|
/// [error_nb_cons ()]
pub fn[T] error_nb_cons() -> T raise {
  err(@lib.str("Not the right number of constructors."))
}

///|
/// [error_module_clash mp1 mp2]
pub fn[T] error_module_clash(
  mp1 : @kernel.ModPath,
  mp2 : @kernel.ModPath,
) -> T raise {
  // OCaml evaluates the operands of [++] right to left
  let p2 = pr_long_mp(mp2)
  let p1 = pr_long_mp(mp1)
  err(
    @lib.str("The Rocq modules ") +
    p1 +
    @lib.str(" and ") +
    p2 +
    @lib.str(" have the same ML name.\n") +
    @lib.str("This is not supported yet. Please do some renaming first."),
  )
}

///|
/// [error_no_module_expr mp]
pub fn[T] error_no_module_expr(mp : @kernel.ModPath) -> T raise {
  err(
    @lib.str("The module ") +
    pr_long_mp(mp) +
    @lib.str(" has no body, it probably comes from\n") +
    @lib.str("some Declare Module outside any Module Type.\n") +
    @lib.str("This situation is currently unsupported by the extraction."),
  )
}

///|
/// [error_singleton_become_prop ind]
pub fn[T] error_singleton_become_prop(ind : @kernel.Inductive) -> T raise {
  // Should be fine, only used for printing and with template poly inductives
  let ind = { glob: IndRef(ind), inst: InfvInst::empty(), }
  err(
    @lib.str("The informative inductive type ") +
    safe_pr_global(ind) +
    @lib.str(" has a Prop instance") +
    @lib.str(".") +
    @lib.fnl() +
    @lib.str("This happens when a sort-polymorphic singleton inductive type\n") +
    @lib.str("has logical parameters, such as (I,I) : (True * True) : Prop.\n") +
    @lib.str("Extraction cannot handle this situation yet.\n") +
    @lib.str("Instead, use a sort-monomorphic type such as (True /\\ True)\n") +
    @lib.str("or extract to Haskell."),
  )
}

///|
/// [error_unknown_module ?loc m]
pub fn[T] error_unknown_module(loc? : @lib.Loc, m : @library.Qualid) -> T raise {
  err(
    loc?,
    @lib.str("Module") +
    @lib.spc() +
    @library.pr_qualid(m) +
    @lib.spc() +
    @lib.str("not found."),
  )
}

///|
/// [lang]: the target language.
#derive(Eq, Debug)
pub(all) enum Lang {
  Ocaml
  Haskell
  Scheme
  JSON
  External(String) // provided by a plugin
}

///|
/// [lang_name l]
pub fn lang_name(l : Lang) -> String {
  match l {
    Ocaml => "OCaml"
    Haskell => "Haskell"
    Scheme => "Scheme"
    JSON => "JSON"
    External(s) => s
  }
}

///|
/// [error_not_modular l]
pub fn[T] error_not_modular(l : Lang) -> T raise {
  err(
    @lib.str("Modular extraction is not supported for ") +
    @lib.str(lang_name(l)) +
    @lib.str(".") +
    @lib.fnl() +
    @lib.str(
      "Use Recursive Extraction or Extraction \"file\" to extract into a single file instead.",
    ),
  )
}

///|
/// [error_not_visible r]
pub fn[T] error_not_visible(r : Global) -> T raise {
  err(
    safe_pr_global(r) +
    @lib.str(" is not directly visible.\n") +
    @lib.str("For example, it may be inside an applied functor.\n") +
    @lib.str("Use Recursive Extraction to get the whole environment."),
  )
}

///|
/// [error_MPfile_as_mod mp b]
pub fn[T] error_MPfile_as_mod(mp : @kernel.ModPath, b : Bool) -> T raise {
  let s1 = if b { "asked" } else { "required" }
  let s2 = if b { "extract some objects of this module or\n" } else { "" }
  err(
    @lib.str(
      "Extraction of file " +
      raw_string_of_modfile(mp) +
      ".v as a module is " +
      s1 +
      ".\n" +
      "Monolithic Extraction cannot deal with this situation.\n" +
      "Please " +
      s2 +
      "use (Recursive) Extraction Library instead.\n",
    ),
  )
}

///|
/// [Term.decompose_prod]: the binders of the products at the head of [c],
/// innermost first.
fn tbl_decompose_prod(
  c : @kernel.Constr,
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) {
  for l = @list.List([]), c = c {
    match c.kind() {
      KProd(x, t, c) => continue l.prepend((x, t)), c
      KCast(c, _, _) => continue l, c
      _ => break (l, c)
    }
  }
}

///|
/// [argnames_of_global r]
fn argnames_of_global(r : Global) -> @list.List[@kernel.Name] raise {
  let env = @library.Global::env()
  let (typ, _) = @kernel.type_of_global_in_context(env, r.glob)
  let (rels, _) = tbl_decompose_prod(env.whd_all(typ))
  rels.rev_map(x => x.0.name)
}

///|
/// [msg_of_implicit k]
pub fn msg_of_implicit(k : KillReason) -> String raise {
  match k {
    Kimplicit(r, i) => {
      let name = match tbl_list_nth(argnames_of_global(r), i - 1) {
        Anonymous => ""
        Name(id) => "(" + id + ") "
      }
      @clib.CString::ordinal(i) +
      " argument " +
      name +
      "of " +
      string_of_globref(r.glob)
    }
    Ktype | Kprop => ""
  }
}

///|
/// [error_remaining_implicit k]
fn[T] error_remaining_implicit(k : KillReason) -> T raise {
  let s = msg_of_implicit(k)
  err(
    @lib.str("An implicit occurs after extraction : " + s + ".") +
    @lib.fnl() +
    @lib.str("Please check your Extraction Implicit declarations.") +
    @lib.fnl() +
    @lib.str("You might also try Unset Extraction SafeImplicits to force") +
    @lib.fnl() +
    @lib.str("the extraction of unsafe code and review it manually."),
  )
}

///|
/// [warn_extraction_remaining_implicit]
let warn_extraction_remaining_implicit : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="extraction-remaining-implicit",
  category=@lib.CoreCategories::extraction(),
  s => {
    @lib.strbrk("At least an implicit occurs after extraction : " + s + ".") +
    @lib.fnl() +
    @lib.strbrk("Extraction SafeImplicits is unset, extracting nonetheless,") +
    @lib.strbrk(
      "but this code is potentially unsafe, please review it manually.",
    )
  },
)

///|
/// [warning_remaining_implicit k]
fn warning_remaining_implicit(k : KillReason) -> Unit raise {
  let s = msg_of_implicit(k)
  warn_extraction_remaining_implicit.warn(s)
}

///|
/// [check_loaded_modfile mp]
pub fn check_loaded_modfile(mp : @kernel.ModPath) -> Unit raise {
  match base_mp(mp) {
    MPfile(dp) =>
      if !@vernac.Library::library_is_loaded(dp) {
        match base_mp(extraction_current_mp()) {
          MPfile(dp_) if dp != dp_ =>
            err(
              @lib.str("Please load library ") +
              dp.print() +
              @lib.str(" first."),
            )
          _ => ()
        }
      }
    _ => ()
  }
}

///|
/// [info_file f]
pub fn info_file(f : String) -> Unit {
  @lib.Flags::if_verbose(
    pp => @lib.Feedback::msg_info(pp),
    @lib.str("The file " + f + " has been created by extraction."),
  )
}
