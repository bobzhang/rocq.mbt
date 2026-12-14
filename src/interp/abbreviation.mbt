// Port of interp/abbreviation.ml: abbreviations ("Notation foo := t"
// without symbols).
//
// Deviations:
// * The functions of the OCaml module (generic names such as [declare],
//   [fold], [interp], [import]) are static methods of the namespace
//   [Abbreviation]: [Abbreviation::fold(...)], [Abbreviation::interp(...)],
//   ...; [import] / [declare] are [Abbreviation::import_] /
//   [Abbreviation::declare_] (reserved words), the labelled argument [~use]
//   is [use_~], [~local] is [local_~].
// * The abstract type [data] (= [full_path * abbreviation]) is the struct
//   [AbbreviationData]; the record [abbreviation] (the library object
//   payload) is the abstract struct [AbbrAbbreviation] (abstract rather
//   than [priv] because it is a field type of [AbbreviationData]).
// * [KerName.Map] is a sorted map on [@kernel.KerName] (structural order:
//   [fold] visits the abbreviations in that order).
// * [find_interp] and [toggle] raise [@library.NotFound] for OCaml's
//   [Not_found]; [KerName.Map.get] in [import] (an anomaly when absent) is
//   an [abort].
// * The summary and the library object are declared at initialisation
//   (top-level [let]s).

///|
/// Namespace for the functions of OCaml's [Abbreviation] module.
pub enum Abbreviation {}

///|
/// [abbreviation]: the payload of the library object.
struct AbbrAbbreviation {
  abbrev_local : @library.Locality
  abbrev_pattern : Interpretation
  abbrev_onlyparsing : Bool
  abbrev_user_warns : @lib.UserWarnWithQf[@library.ExtendedGlobalReference]?
  /// Not really necessary in practice
  abbrev_activated : Bool
  abbrev_src : @lib.Loc?
}

///|
/// [data]: representation of the data associated to an abbreviation (its
/// full path and the declared abbreviation).
pub struct AbbreviationData {
  path : @library.FullPath
  abbrev : AbbrAbbreviation
}

///|
/// [interp a]: the interpretation of abbreviation [a].
pub fn Abbreviation::interp(d : AbbreviationData) -> Interpretation {
  d.abbrev.abbrev_pattern
}

///|
/// [full_path a]: the full path of abbreviation [a].
pub fn Abbreviation::full_path(d : AbbreviationData) -> @library.FullPath {
  d.path
}

///|
/// [enabled a]: whether the abbreviation [a] is enabled.
pub fn Abbreviation::enabled(d : AbbreviationData) -> Bool {
  d.abbrev.abbrev_activated
}

///|
/// [only_parsing a]: whether the abbreviation [a] is only used for parsing.
pub fn Abbreviation::only_parsing(d : AbbreviationData) -> Bool {
  d.abbrev.abbrev_onlyparsing
}

///|
let abbr_table : Ref[@sorted_map.SortedMap[@kernel.KerName, AbbreviationData]] = @library.Summary::ref_(
  name="ABBREVIATIONS",
  @sorted_map.SortedMap::empty(),
)

///|
fn abbr_add(kn : @kernel.KerName, fpa : AbbreviationData) -> Unit {
  abbr_table.val = abbr_table.val.insert(kn, fpa)
}

///|
/// [fold f acc]: folds [f] over the current abbreviation map.
pub fn[A] Abbreviation::fold(
  f : (@kernel.KerName, AbbreviationData, A) -> A raise?,
  acc : A,
) -> A raise? {
  abbr_table.val.fold(init=acc, (acc, k, d) => f(k, d, acc))
}

///|
/// [find_opt k]
pub fn Abbreviation::find_opt(k : @kernel.KerName) -> AbbreviationData? {
  abbr_table.val.get(k)
}

///|
fn abbr_toggle_aux(
  on : Bool,
  use_ : NotationUse,
  k : @kernel.KerName,
  d : AbbreviationData,
) -> Unit raise {
  let sp = d.path
  let data = d.abbrev
  if data.abbrev_activated != on {
    abbr_table.val = abbr_table.val.insert(k, {
      path: sp,
      abbrev: { ..data, abbrev_activated: on },
    })
    match use_ {
      OnlyPrinting => ()
      OnlyParsing | ParsingAndPrinting if on => {
        @library.Nametab::push_abbreviation(
          user_warns?=data.abbrev_user_warns,
          Until(1),
          sp,
          k,
        )
        @library.Nametab::push_abbreviation(Exactly(1), sp, k)
      }
      OnlyParsing | ParsingAndPrinting =>
        @library.Nametab::remove_abbreviation(sp, k)
    }
  }
}

///|
/// [toggle ~on ~use key]: activates (if [on]) or deactivates the
/// abbreviation with the given [key]; raises [NotFound] if there is none.
pub fn Abbreviation::toggle(
  on~ : Bool,
  use_~ : NotationUse,
  k : @kernel.KerName,
) -> Unit raise {
  match abbr_table.val.get(k) {
    Some(d) => abbr_toggle_aux(on, use_, k, d)
    None => raise @library.NotFound
  }
}

///|
/// [toggle_if ~on ~use pred]
pub fn Abbreviation::toggle_if(
  on~ : Bool,
  use_~ : NotationUse,
  filter : (@kernel.KerName, AbbreviationData) -> Bool raise,
) -> Unit raise {
  Abbreviation::fold(
    (k, abbr : AbbreviationData, _) => if abbr.abbrev.abbrev_activated != on &&
      filter(k, abbr) {
      abbr_toggle_aux(on, use_, k, abbr)
    },
    (),
  )
}

///|
fn abbr_is_alias_of_already_visible_name(
  sp : @library.FullPath,
  pat : Interpretation,
) -> Bool raise {
  match pat {
    (_, NRef(ref_, None)) => {
      let (dir, id) = @library.repr_qualid(
        @library.Nametab::shortest_qualid_of_global(
          force_short=true,
          @sorted_set.SortedSet::empty(),
          ref_,
        ),
      )
      dir.is_empty() && id == sp.basename()
    }
    _ => false
  }
}

///|
fn abbr_load_abbreviation(
  i : Int,
  o : ((@library.FullPath, @kernel.KerName), AbbrAbbreviation),
) -> Unit raise {
  let ((sp, kn), abbrev) = o
  if @library.Nametab::exists_cci(sp) {
    @lib.user_err(@lib.str(sp.basename()) + @lib.str(" already exists."))
  }
  abbr_add(kn, { path: sp, abbrev })
  @library.Nametab::push_abbreviation(
    user_warns?=abbrev.abbrev_user_warns,
    Until(i),
    sp,
    kn,
  )
  match abbrev.abbrev_src {
    Some(loc) => @library.Nametab::set_cci_src_loc(Abbrev(kn), loc)
    None => ()
  }
  let pat = abbrev.abbrev_pattern
  if !abbrev.abbrev_onlyparsing &&
    abbrev.abbrev_local != Export &&
    !(i == 1 && abbr_is_alias_of_already_visible_name(sp, pat)) {
    declare_uninterpretation(@library.Global::env(), AbbrevRule(kn), pat)
  }
}

///|
fn abbr_open_abbreviation(
  i : Int,
  o : ((@library.FullPath, @kernel.KerName), AbbrAbbreviation),
) -> Unit raise {
  let ((sp, kn), abbrev) = o
  let pat = abbrev.abbrev_pattern
  if !(i == 1 && abbr_is_alias_of_already_visible_name(sp, pat)) {
    @library.Nametab::push_abbreviation(Exactly(i), sp, kn)
    if !abbrev.abbrev_onlyparsing &&
      i == 1 &&
      abbrev.abbrev_local != SuperGlobal {
      declare_uninterpretation(@library.Global::env(), AbbrevRule(kn), pat)
    }
  }
}

///|
/// [import i sp kn]
pub fn Abbreviation::import_(
  i : Int,
  sp : @library.FullPath,
  kn : @kernel.KerName,
) -> Unit raise {
  let abbrev = match abbr_table.val.get(kn) {
    Some(d) => d.abbrev
    None => abort("Not_found: Abbreviation.import")
  }
  abbr_open_abbreviation(i, ((sp, kn), abbrev))
}

///|
fn abbr_cache_abbreviation(
  d : ((@library.FullPath, @kernel.KerName), AbbrAbbreviation),
) -> Unit raise {
  abbr_load_abbreviation(1, d)
  abbr_open_abbreviation(1, d)
}

///|
fn abbr_subst_abbreviation(
  subst : @kernel.Substitution,
  abbrev : AbbrAbbreviation,
) -> AbbrAbbreviation {
  let abbrev_pattern = subst_interpretation(subst, abbrev.abbrev_pattern)
  { ..abbrev, abbrev_pattern, }
}

///|
fn abbr_classify_abbreviation(
  abbrev : AbbrAbbreviation,
) -> @library.Substitutivity {
  if abbrev.abbrev_local == Local {
    Dispose
  } else {
    Substitute
  }
}

///|
let abbr_in_abbreviation : (String, AbbrAbbreviation) -> @clib.Dyn = @library.declare_named_object({
  ..@library.default_object("ABBREVIATION"),
  cache_function: abbr_cache_abbreviation,
  load_function: abbr_load_abbreviation,
  open_function: @library.filtered_open((i, o) => abbr_open_abbreviation(i, o)),
  subst_function: abbr_subst_abbreviation,
  classify_function: abbr_classify_abbreviation,
})

///|
/// [declare ~local user_warns id ~onlyparsing pat]
pub fn Abbreviation::declare_(
  local_~ : @library.Locality,
  user_warns : @lib.UserWarnWithQf[@library.ExtendedGlobalReference]?,
  id : String,
  onlyparsing~ : Bool,
  pat : Interpretation,
) -> Unit raise {
  let abbrev : AbbrAbbreviation = {
    abbrev_local: local_,
    abbrev_pattern: pat,
    abbrev_onlyparsing: onlyparsing,
    abbrev_user_warns: user_warns,
    abbrev_activated: true,
    abbrev_src: @lib.Loc::get_current_command_loc(),
  }
  @library.Lib::add_leaf(abbr_in_abbreviation(id, abbrev))
}

///|
/// [find_interp kn]: the interpretation of the abbreviation [kn]; raises
/// [NotFound] if [kn] is not mapped. Remark: do not check for activation
/// (if not activated, it is already not supposed to be located).
pub fn Abbreviation::find_interp(
  kn : @kernel.KerName,
) -> Interpretation raise @library.NotFound {
  match abbr_table.val.get(kn) {
    Some(d) => d.abbrev.abbrev_pattern
    None => raise @library.NotFound
  }
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(abbr_table)
  @clib.keep_alive(abbr_in_abbreviation)
}
