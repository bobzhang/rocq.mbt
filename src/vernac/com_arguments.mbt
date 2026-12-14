// Port of vernac/comArguments.ml (and comArguments.mli): the [Arguments]
// command.
//
// Deviations:
// * The libobject [inBidiHints] ("BIDIRECTIONALITY-HINTS") and the warning
//   [arguments-assert] are top-level values registered eagerly with the
//   package (OCaml's module-level [let]s); private helpers carry the prefix
//   [comarg_].
// * [Arguments_renaming.arguments_names] answers an [Option] instead of
//   raising [Not_found]; the [assert] on the number of previous names
//   aborts.
// * [Printer.pr_global] raising [Not_found] inside the warning printer (an
//   uncaught exception upstream, impossible for a reference just located)
//   aborts, since warning printers cannot raise.
// * [~section_local] is the labelled argument [section_local~].
// * The physical-equality test of [subst_bidi_hints] is [physical_equal].

///|
fn comarg_smart_global(
  r : @interp.OrByNotation[@library.Qualid],
) -> @kernel.GlobRef raise {
  let gr = @interp.smart_global(r)
  @interp.add_glob(loc?=r.loc, gr)
  gr
}

///|
fn comarg_cache_bidi_hints(x : (@kernel.GlobRef, Int32?)) -> Unit {
  let (gr, ohint) = x
  match ohint {
    None => @pretyping.clear_bidirectionality_hint(@library.Global::env(), gr)
    Some(nargs) =>
      @pretyping.add_bidirectionality_hint(@library.Global::env(), gr, nargs)
  }
}

///|
fn comarg_subst_bidi_hints(
  subst : @kernel.Substitution,
  orig : (@kernel.GlobRef, Int32?),
) -> (@kernel.GlobRef, Int32?) {
  let (gr, ohint) = orig
  let gr_ = @library.subst_global_reference(subst, gr)
  if physical_equal(gr, gr_) {
    orig
  } else {
    (gr_, ohint)
  }
}

///|
fn comarg_discharge_bidi_hints(
  x : (@kernel.GlobRef, Int32?),
) -> (@kernel.GlobRef, Int32?)? raise {
  let (gr, ohint) = x
  if gr is VarRef(_) && @library.Global::is_in_section(gr) {
    None
  } else {
    let vars = @library.Global::section_instance(gr)
    let n = vars.length()
    Some((gr, ohint.map(h => n + h)))
  }
}

///|
let comarg_in_bidi_hints : ((@kernel.GlobRef, Int32?)) -> @clib.Dyn = @library.declare_object({
    ..@library.default_object("BIDIRECTIONALITY-HINTS"),
    load_function: (_, r) => comarg_cache_bidi_hints(r),
    cache_function: r => comarg_cache_bidi_hints(r),
    classify_function: _ => Substitute,
    subst_function: comarg_subst_bidi_hints,
    discharge_function: x => comarg_discharge_bidi_hints(x),
  },
)

///|
let comarg_warn_arguments_assert : @lib.WarnMsg[@kernel.GlobRef] = @lib.CWarnings::create(
  name="arguments-assert",
  category=@lib.CoreCategories::vernacular(),
  sr => {
    let pr = @printing.pr_global(sr) catch {
      @library.NotFound => abort("Printer.pr_global: Not_found")
    }
    @lib.strbrk("This command is just asserting the names of arguments of ") +
    pr +
    @lib.strbrk(". If this is what you want, add ") +
    @lib.strbrk("': assert' to silence the warning. If you want ") +
    @lib.strbrk("to clear implicit arguments, add ': clear implicits'. ") +
    @lib.strbrk("If you want to clear notation scopes, add ': clear scopes'")
  },
)

///|
/// [Name.print]
fn comarg_name_print(na : @kernel.Name) -> @lib.Pp {
  match na {
    Anonymous => @lib.str("_")
    Name(id) => @lib.str(id)
  }
}

///|
fn[T] comarg_err_incompat(x : String, y : String) -> T raise {
  @lib.user_err(
    @lib.str("Options \"" + x + "\" and \"" + y + "\" are incompatible."),
  )
}

///|
fn[T] comarg_err_extra_args(names : @list.List[@kernel.Name]) -> T raise {
  @lib.user_err(
    @lib.strbrk("Extra arguments: ") +
    @lib.prlist_with_sep(@lib.pr_comma, comarg_name_print, names) +
    @lib.str("."),
  )
}

///|
fn[T] comarg_err_missing_args(names : @list.List[@kernel.Name]) -> T raise {
  @lib.user_err(
    @lib.strbrk("The following arguments are not declared: ") +
    @lib.prlist_with_sep(@lib.pr_comma, comarg_name_print, names) +
    @lib.str("."),
  )
}

///|
fn comarg_check_extra_args(
  extra_args : @list.List[VernacOneArgumentStatus],
) -> Unit raise {
  match extra_args {
    Empty => ()
    More({ notation_scope: Empty, .. }, tail=_) =>
      @lib.user_err(@lib.str("Extra arguments should specify scopes."))
    More({ notation_scope: More(_, tail=_), .. }, tail=args) =>
      comarg_check_extra_args(args)
  }
}

///|
fn comarg_names_union(
  names1 : @list.List[@kernel.Name],
  names2 : @list.List[@kernel.Name],
) -> @list.List[@kernel.Name] raise {
  match (names1, names2) {
    (Empty, Empty) => @list.List([])
    (More(_), Empty) => names1
    (Empty, More(_)) => names2
    (More(Name(_) as name, tail=names1), More(Anonymous, tail=names2))
    | (More(Anonymous, tail=names1), More(Name(_) as name, tail=names2)) =>
      comarg_names_union(names1, names2).prepend(name)
    (More(name1, tail=names1), More(name2, tail=names2)) =>
      if name1 == name2 {
        comarg_names_union(names1, names2).prepend(name1)
      } else {
        @lib.user_err(
          @lib.str("Argument lists should agree on the names they provide."),
        )
      }
  }
}

///|
/// [List.lastn n l]
fn[A] comarg_lastn(n : Int32, l : @list.List[A]) -> @list.List[A] {
  let len = l.length()
  if len < n {
    abort("List.lastn")
  }
  l.drop(len - n)
}

///|
/// [vernac_arguments ~section_local reference args more_implicits flags]:
/// the [Arguments] command. [args] is the main list of arguments statuses,
/// [more_implicits] a list of extra lists of implicit statuses.
pub fn vernac_arguments(
  section_local~ : Bool,
  reference : @interp.OrByNotation[@library.Qualid],
  args : @list.List[VernacArgumentStatus],
  more_implicits : @list.List[
    @list.List[(@kernel.Name, @pretyping.BindingKind)],
  ],
  flags : @list.List[ArgumentsModifier],
) -> Unit raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let assert_flag = flags.contains(Assert)
  let rename_flag = flags.contains(Rename)
  let clear_scopes_flag = flags.contains(ClearScopes)
  let extra_scopes_flag = flags.contains(ExtraScopes)
  let clear_implicits_flag = flags.contains(ClearImplicits)
  let default_implicits_flag = flags.contains(DefaultImplicits)
  let never_unfold_flag = flags.contains(SimplNeverUnfold)
  let nomatch_flag = flags.contains(SimplDontExposeCase)
  let clear_red_flag = flags.contains(ClearReduction)
  let clear_bidi_hint = flags.contains(ClearBidiHint)
  if assert_flag && rename_flag {
    comarg_err_incompat("assert", "rename")
  }
  if clear_scopes_flag && extra_scopes_flag {
    comarg_err_incompat("clear scopes", "extra scopes")
  }
  if clear_implicits_flag && default_implicits_flag {
    comarg_err_incompat("clear implicits", "default implicits")
  }
  let (args, nargs_for_red, nargs_before_bidi) = {
    let mut acc : @list.List[VernacOneArgumentStatus] = @list.List([])
    let mut red : Int32? = None
    let mut bidi : Int32? = None
    let mut i = 0
    for arg in args {
      match arg {
        RealArg(arg) => {
          acc = acc.prepend(arg)
          i = i + 1
        }
        VolatileArg => {
          if red is Some(_) {
            @lib.user_err(@lib.str("The \"/\" modifier may only occur once."))
          }
          red = Some(i)
        }
        BidiArg => {
          if bidi is Some(_) {
            @lib.user_err(@lib.str("The \"&\" modifier may only occur once."))
          }
          bidi = Some(i)
        }
      }
    }
    (acc.rev(), red, bidi)
  }
  let sr = comarg_smart_global(reference)
  let inf_names = {
    let (ty, _) = @kernel.type_of_global_in_context(env, sr)
    @interp.compute_implicits_names(env, sigma, ty).map(x => x.0)
  }
  let prev_names = match @pretyping.arguments_names(env, sr) {
    Some(names) => names
    None => inf_names
  }
  let num_args = inf_names.length()
  if num_args != prev_names.length() {
    abort("ComArguments.vernac_arguments: assertion failed")
  }
  let names_of = (args : @list.List[VernacOneArgumentStatus]) => {
    args.map(a => a.name)
  }

  // Checks
  let (args, scopes) = {
    let scopes = args.map(a => a.notation_scope)
    if args.length() > num_args {
      let extra_args = args.drop(num_args)
      let args = args.take(num_args)
      if extra_scopes_flag {
        comarg_check_extra_args(extra_args)
        (args, scopes)
      } else {
        comarg_err_extra_args(names_of(extra_args))
      }
    } else {
      (args, scopes)
    }
  }
  if nargs_for_red is Some(n) && n > num_args {
    @lib.user_err(
      @lib.str("The \"/\" modifier should be put before any extra scope."),
    )
  }
  if nargs_before_bidi is Some(n) && n > num_args {
    @lib.user_err(
      @lib.str("The \"&\" modifier should be put before any extra scope."),
    )
  }
  let scopes_specified = scopes.any(s => !s.is_empty())
  if scopes_specified && clear_scopes_flag {
    @lib.user_err(
      @lib.str(
        "The \"clear scopes\" flag is incompatible with scope annotations.",
      ),
    )
  }
  let names = args.map(a => a.name)
  let names = more_implicits.map(l => l.map(x => x.0)).prepend(names)
  let mut rename_flag_required = false
  let mut example_renaming : (@kernel.Name, @kernel.Name)? = None
  let names = {
    let mut acc : @list.List[@kernel.Name] = @list.List([])
    for n in names {
      acc = comarg_names_union(acc, n)
    }
    acc
  }
  fn rename(
    prev_names : @list.List[@kernel.Name],
    names : @list.List[@kernel.Name],
  ) -> @list.List[@kernel.Name] raise {
    match (prev_names, names) {
      (Empty, Empty) => @list.List([])
      (Empty, More(_)) => comarg_err_extra_args(names)
      // Error messages are expressed in terms of original names, not
      // renamed ones.
      (More(_), Empty) if assert_flag =>
        comarg_err_missing_args(comarg_lastn(prev_names.length(), inf_names))
      (More(_), Empty) => prev_names
      (More(prev, tail=prev_names), More(Anonymous, tail=names)) =>
        rename(prev_names, names).prepend(prev)
      (More(prev, tail=prev_names), More(Name(_) as name, tail=names)) => {
        if prev != name {
          // save_example_renaming
          rename_flag_required = rename_flag_required || prev != Anonymous
          if example_renaming is None {
            example_renaming = Some((prev, name))
          }
        }
        rename(prev_names, names).prepend(name)
      }
    }
  }

  let names = rename(prev_names, names)
  let renaming_specified = example_renaming is Some(_)
  if rename_flag_required && !rename_flag {
    let msg = match example_renaming {
      None =>
        @lib.strbrk(
          "To rename arguments the \"rename\" flag must be specified.",
        )
      Some((o, n)) =>
        @lib.strbrk("Flag \"rename\" expected to rename ") +
        comarg_name_print(o) +
        @lib.strbrk(" into ") +
        comarg_name_print(n) +
        @lib.str(".")
    }
    @lib.user_err(msg)
  }
  let implicits = args.map(a => (a.name, a.implicit_status))
  let implicits = more_implicits.prepend(implicits)
  let implicits_specified = match implicits {
    More(l, tail=Empty) => l.any(x => !(x.1 is Explicit))
    _ => true
  }
  if implicits_specified && clear_implicits_flag {
    @lib.user_err(
      @lib.str(
        "The \"clear implicits\" flag must be omitted if implicit annotations are given.",
      ),
    )
  }
  if implicits_specified && default_implicits_flag {
    @lib.user_err(
      @lib.str(
        "The \"default implicits\" flag is incompatible with implicit annotations.",
      ),
    )
  }
  let rargs = args
    .mapi((i, a) => (i, a.recarg_like))
    .filter_map(x => if x.1 { Some(x.0) } else { None })
  let red_behavior : @pretyping.ReductionBehaviour? = match
    (clear_red_flag, never_unfold_flag, nomatch_flag, rargs, nargs_for_red) {
    (true, true, _, _, _) => comarg_err_incompat("clear simpl", "simpl never")
    (true, false, true, _, _) =>
      comarg_err_incompat("clear simpl", "simpl nomatch")
    (true, false, false, More(_), _) => comarg_err_incompat("clear simpl", "!")
    (true, false, false, Empty, Some(_)) =>
      comarg_err_incompat("clear simpl", "/")
    (false, true, false, Empty, None) => Some(NeverUnfold)
    (false, true, true, _, _) =>
      comarg_err_incompat("simpl never", "simpl nomatch")
    (false, true, _, More(_), _) => comarg_err_incompat("simpl never", "!")
    (false, true, _, _, Some(_)) => comarg_err_incompat("simpl never", "/")
    (_, false, false, Empty, None) => None
    (false, false, false, _, _) =>
      Some(UnfoldWhen({ nargs: nargs_for_red, recargs: rargs, }))
    (false, false, true, _, _) =>
      Some(UnfoldWhenNoMatch({ nargs: nargs_for_red, recargs: rargs, }))
  }
  let red_modifiers_specified = red_behavior is Some(_)
  let bidi_hint_specified = nargs_before_bidi is Some(_)
  if bidi_hint_specified && clear_bidi_hint {
    comarg_err_incompat("clear bidirectionality hint", "&")
  }

  // Actions
  if renaming_specified {
    @pretyping.rename_arguments(section_local, sr, names)
  }
  if scopes_specified || clear_scopes_flag {
    let scopes = scopes.map(l => {
      l.map(sc => {
        let v = sc.v
        try {
          ignore(@interp.find_scope(v.1))
          v
        } catch {
          e if @lib.Loc::strip(e) is @lib.UserError(_) =>
            (v.0, @interp.find_delimiters_scope(loc?=sc.loc, v.1))
          e => raise e
        }
      })
    })
    @interp.declare_arguments_scope(
      section_local,
      comarg_smart_global(reference),
      scopes,
    )
  }
  if implicits_specified || clear_implicits_flag {
    @interp.set_implicits(
      section_local,
      comarg_smart_global(reference),
      implicits,
    )
  }
  if default_implicits_flag {
    @interp.declare_implicits(section_local, comarg_smart_global(reference))
  }
  if red_modifiers_specified || clear_red_flag {
    match sr {
      ConstRef(c) =>
        @pretyping.ReductionBehaviour::set(
          local_=section_local,
          c,
          red_behavior,
        )
      _ =>
        @lib.user_err(
          @lib.strbrk("Modifiers of the behavior of the simpl tactic ") +
          @lib.strbrk("are relevant for constants only."),
        )
    }
  }
  if nargs_before_bidi is Some(n) {
    if section_local {
      @pretyping.add_bidirectionality_hint(env, sr, n)
    } else {
      @library.Lib::add_leaf(comarg_in_bidi_hints((sr, Some(n))))
    }
  }
  if clear_bidi_hint {
    if section_local {
      @pretyping.clear_bidirectionality_hint(env, sr)
    } else {
      @library.Lib::add_leaf(comarg_in_bidi_hints((sr, None)))
    }
  }
  if !(renaming_specified ||
    implicits_specified ||
    scopes_specified ||
    red_modifiers_specified ||
    bidi_hint_specified) &&
    flags.is_empty() {
    comarg_warn_arguments_assert.warn(sr)
  }
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(comarg_in_bidi_hints)
  @clib.keep_alive(comarg_warn_arguments_assert)
}
