// Port of printing/reversiblePrinting.ml: support for the [Printing
// Reversible Up To ...] flags: when one of them is set, terms are printed
// in a form whose reparsing is checked to produce a term equal to the
// original one, up to the equivalence selected by the flag. If the check
// fails, printing options (coercions, implicit arguments, notations off,
// universes, parentheses, and finally all raw printing options) are
// progressively turned on until the printed form passes the check; if no
// form does, the most explicit form is printed and a [reversible-printing]
// warning is emitted.
//
// Deviations:
// * [kind] is [ReversibleKind] ([Term] / [Type] are [RTerm] / [RType]);
//   [mode] is [ReversibleMode].
// * The options and the summary are registered when the package is
//   initialised (top-level [let]s and [fn init]).
// * [Util.try_finally] is [defer]: the warning flags (in [no_warnings])
//   and [in_check] (in [checked_extern]) are also restored when the checked
//   function raises. Restoring the warning flags cannot fail
//   (they were read with [CWarnings.get_flags]); a failure aborts.
// * [Conversion.generic_conv] in [is_conv_modulo_universes] has error type
//   [Unit] (OCaml: [Util.Empty.t]); an error payload aborts as
//   [Util.Empty.abort] would.
// * The [extern] callback takes the printing flags as a positional
//   argument (OCaml: [~flags]).

///|
/// [kind]: whether the printed expression stands for a term or a type,
/// which determines how its reparsing is elaborated.
#derive(Eq, Debug)
pub(all) enum ReversibleKind {
  RTerm
  RType
}

///|
/// [mode]
#derive(Eq, Debug)
pub(all) enum ReversibleMode {
  /// The reparsed term, with its holes, must unify with the original term
  /// (holes and universes get instantiated by unification).
  UpToUnification
  /// The reparsed term must elaborate on its own to a term convertible
  /// with the original one when sorts and universes are ignored entirely.
  UpToConversionModuloSortsAndUniverses
  /// The reparsed term must elaborate on its own to a term convertible
  /// with the original one when universe levels are ignored but sort
  /// qualities must agree.
  UpToConversionModuloUniverses
  /// The reparsed term must elaborate on its own to a term convertible
  /// with the original one, allowing new universe (in)equations to be
  /// enforced on the universes introduced by the reparsing.
  UpToConversionModuloUniverseUnification
  /// The reparsed term must elaborate on its own to a term convertible
  /// with the original one, with universe (in)equations valid in the
  /// current graph.
  UpToConversion
}

///|
fn mode_eq(m1 : ReversibleMode, m2 : ReversibleMode) -> Bool {
  m1 == m2
}

///|
/// The single piece of state behind the flags below, and the only one
/// registered with the summary.
let current_mode : Ref[ReversibleMode?] = @library.Summary::ref_(
  name="printing-reversible-mode",
  None,
)

///|
/// These flags behave like a radio button: setting one unsets the others;
/// unsetting the one currently set disables the check. They are all views
/// of [current_mode], which is what the summary tracks, so they are
/// declared without a summary entry of their own.
fn declare_mode_option(key : Array[String], mode : ReversibleMode) -> Unit {
  @library.declare_option(no_summary=true, kind=@library.bool_kind, {
    optstage: Interp,
    optdepr: None,
    optkey: key,
    optread: () => {
      match current_mode.val {
        Some(m) => mode_eq(m, mode)
        None => false
      }
    },
    optwrite: b => {
      if b {
        current_mode.val = Some(mode)
      } else {
        match current_mode.val {
          Some(m) if mode_eq(m, mode) => current_mode.val = None
          _ => ()
        }
      }
    },
  }) catch {
    e =>
      abort(
        "ReversiblePrinting: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
fn init_reversible_printing() -> Unit {
  declare_mode_option(
    ["Printing", "Reversible", "Up", "To", "Unification"],
    UpToUnification,
  )
  declare_mode_option(
    [
      "Printing", "Reversible", "Up", "To", "Conversion", "Modulo", "Sorts", "And",
      "Universes",
    ],
    UpToConversionModuloSortsAndUniverses,
  )
  declare_mode_option(
    ["Printing", "Reversible", "Up", "To", "Conversion", "Modulo", "Universes"],
    UpToConversionModuloUniverses,
  )
  declare_mode_option(
    [
      "Printing", "Reversible", "Up", "To", "Conversion", "Modulo", "Universe", "Unification",
    ],
    UpToConversionModuloUniverseUnification,
  )
  declare_mode_option(
    ["Printing", "Reversible", "Up", "To", "Conversion"],
    UpToConversion,
  )
}

///|
fn pr_mode(m : ReversibleMode) -> @lib.Pp {
  match m {
    UpToUnification => @lib.str("unification")
    UpToConversionModuloSortsAndUniverses =>
      @lib.str("conversion modulo sorts and universes")
    UpToConversionModuloUniverses => @lib.str("conversion modulo universes")
    UpToConversionModuloUniverseUnification =>
      @lib.str("conversion modulo universe unification")
    UpToConversion => @lib.str("conversion")
  }
}

///|
let warn_not_reversible : @lib.WarnMsg[ReversibleMode] = @lib.CWarnings::create(
  name="reversible-printing",
  mode => {
    @lib.strbrk(
      "The printed form of this term could not be re-parsed and re-elaborated to an equal term (up to ",
    ) +
    pr_mode(mode) +
    @lib.strbrk("), even with all printing options turned on.")
  },
)

///|
let lconstr_eoi : @parsing.Entry[@interp.ConstrExpr] = @parsing.Procq::eoi_entry(
  @parsing.lconstr,
)

///|
/// Successively more explicit printing flags: coercions, implicit
/// arguments, no notations, universes (first with, then without
/// notations), parentheses, ending with the equivalent of [Printing All]
/// plus [Printing Universes] and [Printing Parentheses]. Unsetting
/// notations is tried after implicit arguments and before universes, but
/// is not kept when escalating to universes: configurations are ordered by
/// explicitness, not included in each other. Only extern/detype-level flags
/// and the [parentheses] flag may vary along the ladder: the rendering of
/// the returned [constr_expr] must be fully determined by the returned
/// flags (see [of_printing_flags]).
fn ladder(flags : @pretyping.PrintingFlags) -> Array[@pretyping.PrintingFlags] {
  let e0 = flags.extern_
  let e1 = { ..e0, coercions: true, }
  let e2 = { ..e1, implicits: true, implicits_defensive: true, }
  let e3 = { ..e2, notations: false, }
  let d4 = { ..flags.detype, universes: true, }
  let e5 = { ..e3, parentheses: true, }
  let raw = @pretyping.PrintingFlags::make_raw(flags)
  let raw : @pretyping.PrintingFlags = {
    detype: { ..raw.detype, universes: true, },
    extern_: { ..raw.extern_, parentheses: true, },
  }
  [
    flags,
    { ..flags, extern_: e1, },
    { ..flags, extern_: e2, },
    { ..flags, extern_: e3, },
    { detype: d4, extern_: e2, },
    { detype: d4, extern_: e3, },
    { detype: d4, extern_: e5, },
    raw,
  ]
}

///|
/// Reparsing a term can spuriously emit warnings (e.g. deprecation
/// warnings for notations it reuses); silence them during the check.
fn[A] no_warnings(f : () -> A raise) -> A raise {
  let saved = @lib.CWarnings::get_flags()
  @lib.CWarnings::set_flags("-all")
  let restore = () => {
    @lib.CWarnings::set_flags(saved) catch {
      e =>
        abort(
          "ReversiblePrinting: cannot restore the warning flags: " +
          @lib.string_of_ppcmds(@lib.CErrors::print(e)),
        )
    }
  }
  defer restore()
  f()
}

///|
/// Conversion for the [UpToConversionModuloUniverses] mode: universe
/// levels (and the level components of universe instances) are ignored,
/// but sort qualities must agree.
let modulo_universes_compare : @kernel.UniverseCompare[Unit, Unit] = {
  compare_sorts: (_pb, s1, s2, _) => {
    if @kernel.quality_eq(s1.quality(), s2.quality()) {
      Ok(())
    } else {
      Err(None)
    }
  },
  compare_instances: (_flex, i1, i2, _) => {
    if rev_quality_array_eq(i1.quals, i2.quals) {
      Ok(())
    } else {
      Err(None)
    }
  },
  compare_cumul_instances: (_pb, _variance, i1, i2, _) => {
    if rev_quality_array_eq(i1.quals, i2.quals) {
      Ok(())
    } else {
      Err(None)
    }
  },
}

///|
/// [CArray.equal Sorts.Quality.equal]
fn rev_quality_array_eq(
  q1 : Array[@kernel.Quality],
  q2 : Array[@kernel.Quality],
) -> Bool {
  if q1.length() != q2.length() {
    return false
  }
  for i in 0..<q1.length() {
    if !@kernel.quality_eq(q1[i], q2[i]) {
      return false
    }
  }
  true
}

///|
/// No [eq_constr_nounivs] fast-path here: it would treat sorts of
/// different qualities as equal, defeating the sort-sensitivity we want.
fn is_conv_modulo_universes(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> Bool raise {
  let evars = sigma.evar_handler()
  let env = env.set_universes(sigma.universes())
  match
    @kernel.generic_conv(
      CONV,
      l2r=false,
      @kernel.transparent_state_full,
      env,
      evars~,
      (),
      modulo_universes_compare,
      t1,
      t2,
    ) {
    Ok(_) => true
    Err(None) => false
    Err(Some(_)) => abort("Util.Empty.abort")
  }
}

///|
fn reparses(
  mode~ : ReversibleMode,
  kind~ : ReversibleKind,
  flags~ : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  expr : @interp.ConstrExpr,
) -> Bool raise {
  no_warnings(() => {
    let ppflags = of_printing_flags(flags)
    let str = @lib.string_of_ppcmds(
      pr_lconstr_expr(flags=ppflags, env, sigma, expr),
    )
    let expr = @parsing.Procq::parse_string(lconstr_eoi, str)
    let expected_type : @pretyping.TypingConstraint = match kind {
      RType => IsType
      RTerm => WithoutTypeConstraint
    }
    let (sigma_, t_) = @interp.interp_open_constr(
      env,
      sigma,
      expr,
      expected_type~,
    )
    let no_new_undefined = () => {
      let evs = @engine.undefined_evars_of_term(sigma_, t_)
      for ev in evs {
        if !sigma.mem(ev) {
          return false
        }
      }
      true
    }
    // Conversion (and unification) of terms does not imply that they have
    // convertible types (e.g. binder types of lambdas are not compared), so
    // for terms we compare the types too. For [Type] kind we do not compare
    // the (algebraic) sorts the types live in, as elaboration is anyway
    // allowed to pick different such sorts for the very same expression.
    let pairs = match kind {
      RType => [(t_, t)]
      RTerm => {
        let ty_ = @pretyping.get_type_of(env, sigma_, t_)
        let ty = @pretyping.get_type_of(env, sigma_, t)
        [(ty_, ty), (t_, t)]
      }
    }
    match mode {
      UpToUnification => {
        let mut sigma_ = sigma_
        for p in pairs {
          sigma_ = @pretyping.unify_delay(env, sigma_, p.0, p.1)
        }
        let _ : @engine.EvarMap = @pretyping.solve_unif_constraints_with_heuristics(
          env, sigma_,
        )
        true
      }
      UpToConversionModuloSortsAndUniverses =>
        // Convertibility ignoring sorts and universes entirely
        // ([Reductionops.is_conv_nounivs]): unlike modulo universes
        // below, even sort qualities need not agree.
        no_new_undefined() &&
        pairs.iter().all(p => @pretyping.is_conv_nounivs(env, sigma_, p.0, p.1))
      UpToConversionModuloUniverses =>
        // Convertibility ignoring universe levels (and the level
        // components of instances) but requiring sort qualities to agree.
        no_new_undefined() &&
        pairs.iter().all(p => is_conv_modulo_universes(env, sigma_, p.0, p.1))
      UpToConversionModuloUniverseUnification => {
        // Convertibility enforcing universe unification: the universes
        // introduced by the reparsing may be unified against the original
        // ones through the evar map, but a universe level cannot be set
        // equal to an algebraic universe.
        if !no_new_undefined() {
          return false
        }
        let mut sigma_ = sigma_
        for p in pairs {
          match @pretyping.infer_conv(pb=CONV, env, sigma_, p.0, p.1) {
            Some(s) => sigma_ = s
            None => return false
          }
        }
        true
      }
      UpToConversion =>
        no_new_undefined() &&
        pairs.iter().all(p => @pretyping.is_conv(env, sigma_, p.0, p.1))
    }
  }) catch {
    e => if @lib.CErrors::noncritical(e) { false } else { raise e }
  }
}

///|
/// Printing terms while checking reversibility (e.g. from the elaboration
/// of the reparsed term) must not recursively trigger the check.
let in_check : Ref[Bool] = Ref(false)

///|
/// [checked_extern ~flags ~extern ~kind env sigma c]: the externalization
/// of [c] ([extern] is expected to externalize [c] with the printing flags
/// it receives), together with the printing flags that were used to produce
/// it, to be used for printing it. When no [Printing Reversible] flag is
/// set, this is just [(flags, extern(flags))].
pub fn checked_extern(
  flags~ : @pretyping.PrintingFlags,
  extern_~ : (@pretyping.PrintingFlags) -> @interp.ConstrExpr raise,
  kind~ : ReversibleKind,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@pretyping.PrintingFlags, @interp.ConstrExpr) raise {
  match current_mode.val {
    None => (flags, extern_(flags))
    Some(_) if in_check.val => (flags, extern_(flags))
    Some(mode) => {
      fn aux(
        l : ArrayView[@pretyping.PrintingFlags],
      ) -> (@pretyping.PrintingFlags, @interp.ConstrExpr) raise {
        match l {
          [] => abort("Assert_failure: ReversiblePrinting.checked_extern")
          [flags] => {
            let expr = extern_(flags)
            if !reparses(mode~, kind~, flags~, env, sigma, t, expr) {
              warn_not_reversible.warn(mode)
            }
            (flags, expr)
          }
          [flags, .. rest] => {
            let expr = extern_(flags)
            if reparses(mode~, kind~, flags~, env, sigma, t, expr) {
              (flags, expr)
            } else {
              aux(rest)
            }
          }
        }
      }

      in_check.val = true
      defer {
        in_check.val = false
      }
      aux(ladder(flags)[:])
    }
  }
}
