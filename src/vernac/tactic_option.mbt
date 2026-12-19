// Port of vernac/tactic_option.ml (+ tactic_option.mli): options whose value
// is a tactic (e.g. [Obligation Tactic]), with a locality attribute and a
// libobject.
//
// Deviations:
// - [tac_option_locality] (the type) is [TacOptionLocality]; the attribute
//   [Tactic_option.tac_option_locality] is the value
//   [tac_option_locality].
// - [declare_tactic_option ?default name] returns a [TacticOption] record of
//   the three closures [put] (whose [?loc] is the first, explicit,
//   argument), [get] and [print] instead of a triple; they raise.
// - The [assert false] of [load] / [import] on a [Local] object (not
//   allowed by [classify]) aborts.
// - Non-raising closure: the libobject's [subst_function] cannot raise; a
//   [Not_found] of [Gentactic.subst] (unregistered generic tactic) aborts
//   there.

///|
/// [Tactic_option.tac_option_locality]
#derive(Eq, Debug)
pub(all) enum TacOptionLocality {
  Default
  Global
  Local
  Export
  GlobalAndExport
}

///|
/// [tac_option_locality]: the locality attribute of the commands setting a
/// tactic option.
pub let tac_option_locality : Attribute[TacOptionLocality] = {
  let one = (x : String) => {
    attribute_of_list([(x, single_key_parser(name="Locality", key=x, ()))])
  }
  Attributes::bind(
    Attributes::combine(
      Attributes::combine(one("local"), one("global")),
      one("export"),
    ),
    lge => {
      let ((local_, global), export_) = lge
      match (local_, global, export_) {
        (None, None, None) => Attributes::return_(Default)
        (Some(_), Some(_), _) =>
          @lib.user_err(@lib.str("Cannot combine local and global."))
        (Some(_), _, Some(_)) =>
          @lib.user_err(@lib.str("Cannot combine local and export."))
        (Some(_), None, None) => Attributes::return_(Local)
        (None, Some(_), None) => Attributes::return_(Global)
        (None, None, Some(_)) => Attributes::return_(Export)
        (None, Some(_), Some(_)) => Attributes::return_(GlobalAndExport)
      }
    },
  )
}

///|
/// [warn_default_locality]
let topt_warn_default_locality : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="deprecated-tacopt-without-locality",
  category=@lib.Deprecation::get_generic_cat("8.17"),
  _ => {
    @lib.strbrk(
      "The default and global localities for this command outside " +
      "sections are currently equivalent to the combination of the " +
      "standard meaning of \"global\" (as described in the reference " +
      "manual), \"export\" and re-exporting for every surrounding " +
      "module. It will change to just \"global\" (with the meaning " +
      "used by the \"Set\" command) in a future release.",
    ) +
    @lib.fnl() +
    @lib.strbrk(
      "To preserve the current meaning in a forward compatible way, " +
      "use the attribute \"#[global,export]\" and repeat the command " +
      "with just \"#[export]\" in any surrounding modules. If you " +
      "are fine with the change of semantics, disable this warning.",
    )
  },
)

///|
/// The result of [declare_tactic_option]: [(put, get, print)].
pub struct TacticOption {
  /// [put ?loc local tac]
  put : (@lib.Loc?, TacOptionLocality, @tactics.GlobGenericTactic) -> Unit raise
  /// [get ()]
  get : () -> @engine.Tactic[Unit] raise
  /// [print ()]
  print : () -> @lib.Pp raise
}

///|
/// [declare_tactic_option ?default name]
pub fn declare_tactic_option(
  default? : @tactics.GlobGenericTactic,
  name : String,
) -> TacticOption {
  let current_tactic : Ref[@tactics.GlobGenericTactic?] = @library.Summary::ref_(
    name=name + "-default-tactic",
    default,
  )
  let set_current_tactic = (t : @tactics.GlobGenericTactic?) => {
    current_tactic.val = t
  }
  let cache = (o : (TacOptionLocality, @tactics.GlobGenericTactic?)) => {
    let (_, tac) = o
    set_current_tactic(tac)
  }
  let load = (_ : Int32, o : (TacOptionLocality, @tactics.GlobGenericTactic?)) => {
    let (local_, tac) = o
    match local_ {
      Default | Global | GlobalAndExport => set_current_tactic(tac)
      Export => ()
      Local => abort("Assert_failure vernac/tactic_option.ml") // not allowed by classify
    }
  }
  let import_ = (
    i : Int32,
    o : (TacOptionLocality, @tactics.GlobGenericTactic?),
  ) => {
    let (local_, tac) = o
    match local_ {
      GlobalAndExport | Export => if i == 1 { set_current_tactic(tac) }
      Default | Global => set_current_tactic(tac)
      Local => abort("Assert_failure vernac/tactic_option.ml") // not allowed by classify
    }
  }
  let classify = (o : (TacOptionLocality, @tactics.GlobGenericTactic?)) => {
    match o.0 {
      Local => @library.Substitutivity::Dispose
      Default | Global | Export | GlobalAndExport => Substitute
    }
  }
  let subst = (
    s : @kernel.Substitution,
    o : (TacOptionLocality, @tactics.GlobGenericTactic?),
  ) => {
    let (local_, tac) = o
    // non-raising closure (Libobject [subst_function]): [Gentactic.subst]'s
    // [Not_found] aborts here
    (
      local_,
      tac.map(t => {
        @tactics.Gentactic::subst(s, t) catch {
          e => abort("Tactic_option: " + e.to_string())
        }
      }),
    )
  }
  let input : ((TacOptionLocality, @tactics.GlobGenericTactic?)) -> @clib.Dyn = @library.declare_object({
      ..@library.default_object(name),
      cache_function: o => cache(o),
      load_function: (i, o) => load(i, o),
      // can't simple_open: crappy behaviour when superglobal
      open_function: @library.filtered_open((i, o) => import_(i, o)),
      classify_function: classify,
      subst_function: subst,
    },
  )
  let put = (
    loc : @lib.Loc?,
    local_ : TacOptionLocality,
    tac : @tactics.GlobGenericTactic,
  ) => {
    match local_ {
      Default =>
        if !@library.Lib::sections_are_opened() {
          topt_warn_default_locality.warn((), loc?)
        }
      Local => ()
      Export | Global | GlobalAndExport =>
        if @library.Lib::sections_are_opened() {
          @lib.user_err(
            loc?,
            @lib.str(
              "This locality is not supported inside sections by this command.",
            ),
          )
        }
    }
    @library.Lib::add_leaf(input((local_, Some(tac))))
  }
  let get = () => {
    match current_tactic.val {
      None => @engine.tcl_unit(())
      Some(tac) => @tactics.Gentactic::interp(tac)
    }
  }
  let print = () => {
    match current_tactic.val {
      None => @lib.str("<unset>")
      Some(tac) => {
        let env = @library.Global::env()
        let sigma = @engine.EvarMap::from_env(env)
        @tactics.Gentactic::print_glob(env, sigma, tac)
      }
    }
  }
  { put, get, print, }
}
