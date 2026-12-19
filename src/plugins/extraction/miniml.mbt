// Port of plugins/extraction/miniml.ml (+ miniml.mli): the target language
// of extraction, a core ML called MiniML.
//
// Naming convention of the package (all the modules of the dune library
// extraction_plugin share this MoonBit package; see also the header of
// init_order.mbt):
// - Types are the CamelCase versions of the OCaml type names ([ml_ast] is
//   [MlAst], [Common.State.t] is [State], [Table.t] is [Table],
//   [Miniml.global] is [Global], ['s language_descr] is
//   [LanguageDescr[S]]); constructors keep their OCaml names, except
//   [Tvar'], which is [TvarPrime] (and [var2var'] is [var2var_prime]).
//   OCaml submodules with a type are MoonBit types with methods
//   ([InfvInst::generate], [Mlenv::push_gen], [State::make],
//   [State::get_table], ...).
// - Values keep their OCaml names as package-level functions. When two
//   core modules of the library define the same top-level name, the one
//   of the module that comes LATER in the link order gets the module name
//   as a prefix: Table's option getter [type_expand] keeps its name and
//   [Mlutil.type_expand] is [mlutil_type_expand]; Extraction's
//   [extract_inductive], [type_expunge] and [type_expunge_from_sign] are
//   [extraction_extract_inductive], [extraction_type_expunge],
//   [extraction_type_expunge_from_sign] (Table's [extract_inductive] and
//   Mlutil's [type_expunge*] keep their names). The modules of the backends
//   (Ocaml, Haskell, Scheme, Json), which define the same printers, prefix
//   every top-level item with their module name ([ocaml_pp_expr],
//   [haskell_keywords], ...), except the exported descriptions, which are
//   already prefixed upstream ([ocaml_descr], [haskell_descr],
//   [scheme_descr], [json_descr]). Common's [pp_apply], [pp_global],
//   [pp_global_name], [pp_global_with_key], [unquote], [fnl] keep their
//   names (Scheme's [unquote] is [scheme_unquote], Ocaml's [pp_global] is
//   [ocaml_pp_global], ...).
// - A long module is split into [<module>.mbt] and [<module>_part2.mbt]
//   (table, mlutil), in upstream source order.
// - Private helpers that are not upstream, and private upstream helpers
//   whose name is taken in the package, carry a module prefix: [mini_]
//   (Miniml), [tbl_] (Table), [mlu_] (Mlutil), [com_] (Common), [modu_]
//   (Modutil); later stages use [extr_] (Extraction), [xenv_]
//   (Extract_env), [gext_] (G_extraction).
// - OCaml lists are [@list.List]s, arrays are [Array]s, [Id.t] is
//   [String] (see PORTING.md), [Id.Set.t] is
//   [@sorted_set.SortedSet[String]], [Refset'.t] / [Refmap'.t] are
//   [@sorted_set.SortedSet[Global]] / [@sorted_map.SortedMap[Global, _]]
//   (the [Compare] of [Global] is Table's [GlobOrd.compare]).
//
// Deviations:
// - [InfvInst.t] (an abstract [bool array]) is the struct [InfvInst] with
//   a private array; its [Compare] is [CArray.compare Bool.compare]
//   (length first). [InfvInst.instantiate] aborts on a non-variable
//   quality (OCaml: [assert false]); [ground] aborts on a bound variable
//   (OCaml: an anomaly "Non-ground instance").
// - [Uint63.t] is [Int64], [Float64.t] is [Double] and [Pstring.t] is
//   [Bytes] (their representations in src/kernel).
// - The functions of [language_descr] that print or compute names raise
//   (the printers of the backends raise, as OCaml's raise exceptions);
//   [unquote] does not.

///|
/// [InfvInst.t]: informativity data for sort polymorphism ([true] if
/// informative), one entry per bound sort variable.
#derive(Debug)
struct InfvInst {
  inst : Array[Bool]
}

///|
/// [InfvInst.empty]: no bound sort variables.
pub fn InfvInst::empty() -> InfvInst {
  { inst: [], }
}

///|
/// [InfvInst.compare] ([CArray.compare Bool.compare]).
pub fn InfvInst::compare(i1 : InfvInst, i2 : InfvInst) -> Int32 {
  if physical_equal(i1.inst, i2.inst) {
    return 0
  }
  let len = i1.inst.length()
  let c = len.compare(i2.inst.length())
  if c != 0 {
    return c
  }
  // [CArray.compare] compares from the last element down
  for i = len - 1; i >= 0; i = i - 1 {
    let c = i1.inst[i].compare(i2.inst[i])
    if c != 0 {
      return c
    }
  }
  0
}

///|
/// [InfvInst.equal]
pub fn InfvInst::equal(i1 : InfvInst, i2 : InfvInst) -> Bool {
  InfvInst::compare(i1, i2) == 0
}

///|
pub impl Eq for InfvInst with fn equal(i1, i2) {
  InfvInst::equal(i1, i2)
}

///|
pub impl Compare for InfvInst with fn compare(i1, i2) {
  InfvInst::compare(i1, i2)
}

///|
/// [InfvInst.generate actx]: the 2^n possible instances for this context.
pub fn InfvInst::generate(
  actx : @kernel.AbstractContext,
) -> @list.List[InfvInst] {
  let names = actx.names
  let quals = names.quals.length()
  let init = (n : Int32) => {
    let ans = Array::make(quals, true)
    let mut n = n
    for i in 0..<quals {
      let b = n % 2 == 0
      ans[i] = b
      n = n / 2
    }
    { inst: ans, }
  }
  @list.List(Array::makei(1 << quals, init))
}

///|
/// [InfvInst.default actx]: all sorts informative.
pub fn InfvInst::default(actx : @kernel.AbstractContext) -> InfvInst {
  let names = actx.names
  let quals = names.quals.length()
  { inst: Array::make(quals, true), }
}

///|
/// [InfvInst.ground inst]: from a ground instance returns an informativity
/// instance.
pub fn InfvInst::ground(inst : @kernel.Instance) -> InfvInst {
  let qvars = inst.quals
  let map = (q : @kernel.Quality) => {
    match q {
      QConstant(QProp | QSProp) => false
      QConstant(QType) => true
      QGlobal(_) => true
      QVar(qv) =>
        match qv {
          QV(_) => abort("Anomaly: Non-ground instance")
          QUnif(_, _) | QSecvar(_) => true // informative by default
        }
    }
  }
  { inst: qvars.map(map), }
}

///|
/// [InfvInst.instantiate actx inst]: the other way around.
pub fn InfvInst::instantiate(
  actx : @kernel.AbstractContext,
  inst : InfvInst,
) -> @kernel.Instance {
  let u = @kernel.make_abstract_instance(actx)
  let fl = (l : @kernel.Level) => l
  let fq = (q : @kernel.QVar) => {
    match q.var_index() {
      None => abort("InfvInst.instantiate: assert false")
      Some(i) => if inst.inst[i] { @kernel.qtype } else { @kernel.qsprop }
    }
  }
  u.subst_fn(fq, fl)
}

///|
/// [InfvInst.encode inst]: a string that can be used as an identifier
/// suffix, guaranteed to be injective for instances of the same length.
pub fn InfvInst::encode(inst : InfvInst) -> String? {
  if inst.inst.iter().all(b => b) {
    None
  } else {
    let buf = StringBuilder()
    for b in inst.inst {
      buf.write_char(if b { 'X' } else { 'O' })
    }
    Some(buf.to_string())
  }
}

///|
/// [Miniml.global]
#derive(Debug)
pub(all) struct Global {
  glob : @kernel.GlobRef
  inst : InfvInst
}

///|
/// [Table.GlobOrd.compare]: the order of [Refset'] and [Refmap'] (the
/// "user" order of global references, then the informativity instance).
pub fn Global::compare(g1 : Global, g2 : Global) -> Int32 {
  let c = @kernel.GlobRef::raw_compare(g1.glob, g2.glob)
  if c == 0 {
    InfvInst::compare(g1.inst, g2.inst)
  } else {
    c
  }
}

///|
pub impl Eq for Global with fn equal(g1, g2) {
  Global::compare(g1, g2) == 0
}

///|
pub impl Compare for Global with fn compare(g1, g2) {
  Global::compare(g1, g2)
}

// The [signature] type is used to know how many arguments a CIC object
// expects, and what these arguments will become in the ML object.
//
// We eliminate from terms:
//   1) types
//   2) logical parts
//   3) user-declared implicit arguments of a constant of constructor

///|
/// [kill_reason]
#derive(Debug)
pub(all) enum KillReason {
  Ktype
  Kprop
  Kimplicit(Global, Int32) // n-th arg of a cst or construct
}

///|
/// [sign]
#derive(Debug)
pub(all) enum Sign {
  Keep
  Kill(KillReason)
}

///|
/// [signature]. Convention: outmost lambda/product gives the head of the
/// list.
pub type Signature = @list.List[Sign]

///|
/// [ml_type]: ML type expressions.
#derive(Debug)
pub(all) enum MlType {
  Tarr(MlType, MlType)
  Tglob(Global, @list.List[MlType])
  Tvar(Int32)
  TvarPrime(Int32) // [Tvar']: same as Tvar, used to avoid clash
  Tmeta(MlMeta) // used during ML type reconstruction
  Tdummy(KillReason)
  Tunknown
  Taxiom
}

///|
/// [ml_meta]
#derive(Debug)
pub(all) struct MlMeta {
  id : Int32
  mut contents : MlType?
}

///|
/// [ml_schema]: ML type schema. The integer is the number of variable in
/// the schema.
pub type MlSchema = (Int32, MlType)

///|
/// [inductive_kind]
#derive(Debug)
pub(all) enum InductiveKind {
  Singleton
  Coinductive
  Standard
  Record(@list.List[Global?]) // None for anonymous field
}

///|
/// [ml_ind_packet]: the miniml counterpart of a [one_inductive_body]. If
/// the inductive is logical ([ip_logical = false]), then all other fields
/// are unused. Otherwise, [ip_sign] is a signature concerning the
/// arguments of the inductive, [ip_vars] contains the names of the type
/// variables surviving in ML, [ip_types] contains the ML types of all
/// constructors.
#derive(Debug)
pub(all) struct MlIndPacket {
  ip_typename : String
  ip_typename_ref : Global
  ip_consnames : Array[String]
  ip_consnames_ref : Array[Global]
  ip_logical : Bool
  ip_sign : Signature
  ip_vars : @list.List[String]
  ip_types : Array[@list.List[MlType]]
}

///|
/// [equiv]
#derive(Debug)
pub(all) enum Equiv {
  NoEquiv
  Equiv(@kernel.KerName)
  RenEquiv(String)
}

///|
/// [ml_ind]
#derive(Debug)
pub(all) struct MlInd {
  ind_kind : InductiveKind
  ind_nparams : Int32
  ind_packets : Array[MlIndPacket]
  ind_equiv : Equiv
}

///|
/// [ml_ident]
#derive(Debug)
pub(all) enum MlIdent {
  Dummy
  Id(String)
  Tmp(String)
}

///|
/// [ml_branch]
pub type MlBranch = (@list.List[MlIdent], MlPattern, MlAst)

///|
/// [ml_ast]: ML terms. We store some typing information on constructors
/// and cases to avoid type-unsafe optimisations: either the type of the
/// applied constructor or the type of the head of the match.
///
/// Nota: the constructor [MLtuple] and the extension of [MLcase] to
/// general patterns have been proposed by P.N. Tollitte for his Relation
/// Extraction plugin. [MLtuple] is currently not used by the main
/// extraction, as well as deep patterns.
#derive(Debug)
pub(all) enum MlAst {
  MLrel(Int32)
  MLapp(MlAst, @list.List[MlAst])
  MLlam(MlIdent, MlAst)
  MLletin(MlIdent, MlAst, MlAst)
  MLglob(Global)
  MLcons(MlType, Global, @list.List[MlAst])
  MLtuple(@list.List[MlAst])
  MLcase(MlType, MlAst, Array[MlBranch])
  MLfix(Int32, Array[String], Array[MlAst])
  MLexn(String)
  MLdummy(KillReason)
  MLaxiom(String)
  MLmagic(MlAst)
  MLuint(Int64)
  MLfloat(Double)
  MLstring(Bytes)
  MLparray(Array[MlAst], MlAst)
}

///|
/// [ml_pattern]
#derive(Debug)
pub(all) enum MlPattern {
  Pcons(Global, @list.List[MlPattern])
  Ptuple(@list.List[MlPattern])
  Prel(Int32) // Cf. the idents in the branch. [Prel 1] is the last one.
  Pwild
  Pusual(Global) // Shortcut for Pcons (r,[Prel n;...;Prel 1])
}

///|
/// [ml_decl]: ML declarations.
#derive(Debug)
pub(all) enum MlDecl {
  Dind(MlInd)
  Dtype(Global, @list.List[String], MlType)
  Dterm(Global, MlAst, MlType)
  Dfix(Array[Global], Array[MlAst], Array[MlType])
}

///|
/// [ml_spec]
#derive(Debug)
pub(all) enum MlSpec {
  Sind(MlInd)
  Stype(Global, @list.List[String], MlType?)
  Sval(Global, MlType)
}

///|
/// [ml_specif]
#derive(Debug)
pub(all) enum MlSpecif {
  Spec(MlSpec)
  Smodule(MlModuleType)
  Smodtype(MlModuleType)
}

///|
/// [ml_module_type]
#derive(Debug)
pub(all) enum MlModuleType {
  MTident(@kernel.ModPath)
  MTfunsig(@kernel.MBId, MlModuleType, MlModuleType)
  MTsig(@kernel.ModPath, MlModuleSig)
  MTwith(MlModuleType, MlWithDeclaration)
}

///|
/// [ml_with_declaration]
#derive(Debug)
pub(all) enum MlWithDeclaration {
  ML_With_type(InfvInst, @list.List[String], @list.List[String], MlType)
  ML_With_module(@list.List[String], @kernel.ModPath)
}

///|
/// [ml_module_sig]
pub type MlModuleSig = @list.List[(String, MlSpecif)]

///|
/// [ml_structure_elem]
#derive(Debug)
pub(all) enum MlStructureElem {
  SEdecl(MlDecl)
  SEmodule(MlModule)
  SEmodtype(MlModuleType)
}

///|
/// [ml_module_expr]
#derive(Debug)
pub(all) enum MlModuleExpr {
  MEident(@kernel.ModPath)
  MEfunctor(@kernel.MBId, MlModuleType, MlModuleExpr)
  MEstruct(@kernel.ModPath, MlModuleStructure)
  MEapply(MlModuleExpr, MlModuleExpr)
}

///|
/// [ml_module_structure]
pub type MlModuleStructure = @list.List[(String, MlStructureElem)]

///|
/// [ml_module]
#derive(Debug)
pub(all) struct MlModule {
  ml_mod_expr : MlModuleExpr
  ml_mod_type : MlModuleType
}

// NB: we do not translate the [mod_equiv] field, since [mod_equiv = mp]
// implies that [mod_expr = MEBident mp]. Same with [msb_equiv].

///|
/// [ml_structure]
pub type MlStructure = @list.List[(@kernel.ModPath, MlModuleStructure)]

///|
/// [ml_signature]
pub type MlSignature = @list.List[(@kernel.ModPath, MlModuleSig)]

///|
/// [unsafe_needs]
#derive(Debug, Eq)
pub(all) struct UnsafeNeeds {
  mldummy : Bool
  tdummy : Bool
  tunknown : Bool
  magic : Bool
}

///|
/// ['s language_descr]: the description of a target language (built-in
/// backends and those of other plugins, registered with
/// [register_language], common.mbt).
pub(all) struct LanguageDescr[S] {
  keywords : @sorted_set.SortedSet[String]

  // Concerning the source file
  file_suffix : String
  file_naming : (S, @kernel.DirPath) -> String raise
  // the second argument is a comment to add to the preamble
  preamble : (
    S,
    String,
    @lib.Pp?,
    @sorted_set.SortedSet[@kernel.DirPath],
    UnsafeNeeds,
  ) -> @lib.Pp raise
  pp_struct : (S, MlStructure) -> @lib.Pp raise

  // Concerning a possible interface file
  sig_suffix : String?
  // the second argument is a comment to add to the preamble
  sig_preamble : (
    S,
    String,
    @lib.Pp?,
    @sorted_set.SortedSet[@kernel.DirPath],
    UnsafeNeeds,
  ) -> @lib.Pp raise
  pp_sig : (S, MlSignature) -> @lib.Pp raise

  // for an isolated declaration print
  pp_decl : (S, MlDecl) -> @lib.Pp raise

  // Lexical conventions
  unquote : (String) -> String // e.g. Scheme turns ['] into [~]
  upper_types : Bool // capitalized type names, as in Haskell

  // native types for char and string literals
  char_type : String?
  string_type : String?

  // is modular extraction supported
  modular : Bool

  // toplevel module name of a monolithic extraction, from the file basename
  id_of_filename : (String) -> String raise
}
