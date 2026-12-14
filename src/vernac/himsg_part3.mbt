// Port of vernac/himsg.ml (third part): module, module internalization,
// typeclass, refiner, inductive, primitive, recursion scheme,
// pattern-matching, reduction-tactic, number/string notation, rewrite rule
// and notation-as-reference errors. See himsg.mbt for the deviations.

// Module errors ------------------------------------------------------------------

///|
fn himsg_pr_modpath(mp : @kernel.ModPath) -> @lib.Pp raise {
  @library.pr_qualid(@library.Nametab::shortest_qualid_of_module(mp))
}

///|
/// [pr_modtype_subpath upper mp]. The suffix is kept outermost-first
/// (MoonBit dirpaths are outermost-first).
fn himsg_pr_modtype_subpath(upper : Bool, mp : @kernel.ModPath) -> @lib.Pp {
  fn aux(mp : @kernel.ModPath) -> (@kernel.DirPath, Array[String]) {
    let qid = @library.Nametab::shortest_qualid_of_modtype(mp) catch {
      _ =>
        match mp {
          MPdot(mp_, id) => {
            let (mp, suff) = aux(mp_)
            return (mp, suff + [id])
          }
          _ => abort("Himsg.pr_modtype_subpath")
        }
    }
    let (dir, id) = @library.repr_qualid(qid)
    (@library.add_dirpath_suffix(dir, id), [])
  }

  let (mp, suff) = aux(mp)
  (if suff.is_empty() {
    @lib.mt()
  } else {
    @lib.strbrk(if upper { "Module " } else { "module " }) +
    @kernel.DirPath::make(suff).print() +
    @lib.strbrk(" of ")
  }) +
  mp.print()
}

///|
fn himsg_explain_not_match_error(
  err : @kernel.SignatureMismatchError,
) -> @lib.Pp raise {
  match err {
    InductiveFieldExpected(_) =>
      @lib.strbrk("an inductive definition is expected")
    DefinitionFieldExpected =>
      @lib.strbrk(
        "a definition is expected. Hint: you can rename the inductive or constructor and add a definition mapping the old name to the new name",
      )
    ModuleFieldExpected => @lib.strbrk("a module is expected")
    ModuleTypeFieldExpected => @lib.strbrk("a module type is expected")
    NotConvertibleInductiveField(id, None) =>
      @lib.str("types given to ") + @lib.str(id) + @lib.str(" differ")
    NotConvertibleInductiveField(id, Some((env, typ1, typ2))) => {
      let (typ1, typ2) = himsg_pr_explicit(
        env,
        @engine.EvarMap::from_env(env),
        typ1,
        typ2,
      )
      @lib.str("types given to ") +
      @lib.str(id) +
      @lib.str(" differ:") +
      @lib.spc() +
      @lib.str("expected") +
      @lib.spc() +
      typ2 +
      @lib.spc() +
      @lib.str("but found") +
      @lib.spc() +
      typ1
    }
    NotConvertibleConstructorField(id, None) =>
      @lib.str("types given to constructor ") +
      @lib.str(id) +
      @lib.str(" differ")
    NotConvertibleConstructorField(id, Some((env, typ1, typ2))) => {
      let (typ1, typ2) = himsg_pr_explicit(
        env,
        @engine.EvarMap::from_env(env),
        typ1,
        typ2,
      )
      @lib.str("types given to constructor ") +
      @lib.str(id) +
      @lib.str(" differ:") +
      @lib.spc() +
      @lib.str("expected") +
      @lib.spc() +
      typ2 +
      @lib.spc() +
      @lib.str("but found") +
      @lib.spc() +
      typ1
    }
    NotConvertibleBodyField(None) => @lib.str("the body of definitions differs")
    NotConvertibleBodyField(Some((env, c1, c2))) => {
      let sigma = @engine.EvarMap::from_env(env)
      let (c1, c2) = himsg_pr_explicit(env, sigma, c1, c2)
      @lib.str("the body of definitions differs:") +
      @lib.spc() +
      @lib.str("expected") +
      @lib.spc() +
      c2 +
      @lib.spc() +
      @lib.str("but found") +
      @lib.spc() +
      c1
    }
    NotConvertibleTypeField(env, typ1, typ2) => {
      let (typ1, typ2) = himsg_pr_explicit(
        env,
        @engine.EvarMap::from_env(env),
        typ1,
        typ2,
      )
      @lib.str("expected type") +
      @lib.spc() +
      typ2 +
      @lib.spc() +
      @lib.str("but found type") +
      @lib.spc() +
      typ1
    }
    NotSameConstructorNamesField(got, expected) => {
      let pr_names = (arr : Array[String]) => {
        @lib.prlist_with_sep(@lib.pr_comma, @lib.str, @list.List(arr))
      }
      @lib.str("constructor names differ:") +
      @lib.spc() +
      @lib.str("expected") +
      @lib.spc() +
      pr_names(expected) +
      @lib.spc() +
      @lib.str("but found") +
      @lib.spc() +
      pr_names(got)
    }
    NotSameInductiveNameInBlockField(got, expected) =>
      @lib.str("inductive type names differ:") +
      @lib.spc() +
      @lib.str("expected") +
      @lib.spc() +
      @lib.str(expected) +
      @lib.spc() +
      @lib.str("but found") +
      @lib.spc() +
      @lib.str(got)
    FiniteInductiveFieldExpected(isfinite) => {
      let pr_rec = match isfinite {
        Finite => "inductive"
        CoFinite => "coinductive"
        BiFinite => "non-recursive"
      }
      @lib.str("type is expected to be ") + @lib.str(pr_rec)
    }
    InductiveNumbersFieldExpected(got~, expected~) =>
      @lib.str("number of inductive types differs:") +
      @lib.spc() +
      @lib.str("expected") +
      @lib.spc() +
      @lib.int(expected) +
      @lib.spc() +
      @lib.str("but found") +
      @lib.spc() +
      @lib.int(got)
    InductiveParams(env~, got~, expected~) => {
      let sigma = @engine.EvarMap::from_env(env)
      // OCaml evaluates the operands of [++] right to left
      let pgot = @printing.pr_rel_context(env, sigma, got)
      @lib.str("parameters differs:") +
      @lib.spc() +
      @lib.str("expected") +
      @lib.spc() +
      @printing.pr_rel_context(env, sigma, expected) +
      @lib.spc() +
      @lib.str("but found") +
      @lib.spc() +
      pgot
    }
    InductiveUniformParams(got~, expected~) =>
      @lib.str("number of uniform parameters differ:") +
      @lib.spc() +
      @lib.str("expected") +
      @lib.spc() +
      @lib.int(expected) +
      @lib.spc() +
      @lib.str("but found") +
      @lib.spc() +
      @lib.int(got)
    RecordFieldExpected(isrecord) =>
      @lib.str("type is expected ") +
      @lib.str(if isrecord { "" } else { "not " }) +
      @lib.str("to be a record")
    RecordProjectionsExpected(expected~, got~) => {
      let pr_names = (nal : Array[@kernel.Name]) => {
        @lib.pr_enum(
          (na : @kernel.Name) => {
            match na {
              Name(id) => @lib.str(id)
              _ => @lib.str("_")
            }
          },
          @list.List(nal),
        )
      }
      @lib.str("projection names differ:") +
      @lib.spc() +
      @lib.str("expected") +
      @lib.spc() +
      pr_names(expected) +
      @lib.spc() +
      @lib.str("but found") +
      @lib.spc() +
      pr_names(got)
    }
    NotEqualInductiveAliases(got, expected) =>
      @lib.str("aliases to inductive types do not match:") +
      @lib.spc() +
      @lib.str("expected") +
      @lib.spc() +
      expected.print() +
      @lib.spc() +
      @lib.str("but found") +
      @lib.spc() +
      got.print()
    CumulativeStatusExpected(b) => {
      let status = (b : Bool) => {
        if b {
          @lib.str("cumulative")
        } else {
          @lib.str("non-cumulative")
        }
      }
      @lib.str("a ") +
      status(b) +
      @lib.str(" declaration was expected, but a ") +
      status(!b) +
      @lib.str(" declaration was found")
    }
    PolymorphicStatusExpected(b) => {
      let status = (b : Bool) => {
        if b {
          @lib.str("polymorphic")
        } else {
          @lib.str("monomorphic")
        }
      }
      @lib.str("a ") +
      status(b) +
      @lib.str(" declaration was expected, but a ") +
      status(!b) +
      @lib.str(" declaration was found")
    }
    TemplateStatusExpected(b) => {
      let status = (b : Bool) => {
        if b {
          @lib.str("template")
        } else {
          @lib.str("non-template")
        }
      }
      @lib.str("a ") +
      status(b) +
      @lib.str(" declaration was expected, but a ") +
      status(!b) +
      @lib.str(" declaration was found")
    }
    PrivateStatusExpected(b) => {
      let status = match b {
        None => @lib.str("non-private")
        Some(b) =>
          if b {
            @lib.str("locally private")
          } else {
            @lib.str("private")
          }
      }
      @lib.str("a ") + status + @lib.str(" declaration was expected")
    }
    IncompatibleUniverses(err~, env~, t1~, t2~) => {
      let sigma = @engine.EvarMap::from_env(env)
      let (t1, t2) = himsg_pr_explicit(env, sigma, t1, t2)
      @lib.str("the universe constraints are inconsistent:") +
      @lib.spc() +
      himsg_explain_universe_inconsistency(
        @engine.sort_printer_of_binders(@engine.empty_binders),
        err,
      ) +
      @lib.spc() +
      @lib.str("when comparing") +
      @lib.spc() +
      t1 +
      @lib.spc() +
      @lib.str("and") +
      @lib.spc() +
      t2
    }
    IncompatibleQualities(err~, env~, t1~, t2~) => {
      let sigma = @engine.EvarMap::from_env(env)
      let (t1, t2) = himsg_pr_explicit(env, sigma, t1, t2)
      himsg_explain_elimination_error(
        @engine.quality_printer_of_binders(@engine.empty_binders),
        err,
      ) +
      @lib.spc() +
      @lib.str("when comparing") +
      @lib.spc() +
      t1 +
      @lib.spc() +
      @lib.str("and") +
      @lib.spc() +
      t2
    }
    IncompatiblePolymorphism(env, t1, t2) => {
      let (t1, t2) = himsg_pr_explicit(
        env,
        @engine.EvarMap::from_env(env),
        t1,
        t2,
      )
      @lib.str(
        "conversion of polymorphic values generates additional constraints: ",
      ) +
      @lib.quote(t1) +
      @lib.spc() +
      @lib.str("compared to ") +
      @lib.spc() +
      @lib.quote(t2)
    }
    IncompatibleUnivConstraints(env~, got~, expect~) => {
      let pr_auctx = (auctx : @kernel.AbstractContext) => {
        let auctx = @printing.fill_names(auctx)
        @printing.pr_abstract_universe_binder(
          @engine.EvarMap::from_auctx(env, auctx),
          auctx,
        )
      }
      @lib.str("incompatible polymorphic binders: got") +
      @lib.spc() +
      @lib.h(pr_auctx(got)) +
      @lib.spc() +
      @lib.str("but expected") +
      @lib.spc() +
      @lib.h(pr_auctx(expect)) +
      (if !@kernel.eq_sizes(got.size(), expect.size()) {
        @lib.mt()
      } else {
        @lib.fnl() + @lib.str("(incompatible constraints)")
      })
    }
    IncompatibleVariance => @lib.str("incompatible variance information")
    NotConvertibleRewriteRule(env, t1, t2) => {
      let evd = @engine.EvarMap::from_env(env)
      let (t1, t2) = himsg_pr_explicit(env, evd, t1, t2)
      @lib.str("rewrite rule not satisfied: ") +
      t1 +
      @lib.spc() +
      @lib.str("is not convertible to ") +
      @lib.spc() +
      t2
    }
  }
}

///|
/// [get_submodules trace]: the leading submodule labels of a trace (in
/// the reverse order, as upstream's accumulator) and the rest of it.
fn himsg_get_submodules(
  trace : @list.List[@kernel.SubtypingTraceElt],
) -> (String, @list.List[@kernel.SubtypingTraceElt]) {
  let mut acc : @list.List[String] = @list.List([])
  let mut trace = trace
  while trace is More(Submodule(l), tail~) {
    acc = acc.prepend(l)
    trace = tail
  }
  (acc.to_array().join("."), trace)
}

///|
fn himsg_print_trace(trace : @list.List[@kernel.SubtypingTraceElt]) -> @lib.Pp {
  match trace {
    Empty => abort("Himsg.print_trace")
    More(Submodule(_), ..) => {
      let (submodules, trace) = himsg_get_submodules(trace)
      @lib.str(submodules) +
      (if trace.is_empty() {
        @lib.mt()
      } else {
        @lib.spc() + @lib.str("in ") + himsg_print_trace(trace)
      })
    }
    More(FunctorArgument(n), tail=trace) =>
      @lib.str("the ") +
      @lib.str(@clib.CString::ordinal(n)) +
      @lib.str(" functor argument") +
      (if trace.is_empty() {
        @lib.mt()
      } else {
        @lib.spc() + @lib.str("of ") + himsg_print_trace(trace)
      })
  }
}

///|
fn himsg_explain_signature_mismatch(
  trace : @list.List[@kernel.SubtypingTraceElt],
  l : String,
  why : @kernel.SignatureMismatchError,
) -> @lib.Pp raise {
  let (submodules, trace) = himsg_get_submodules(trace)
  let l = if submodules.is_empty() {
    @lib.str(l)
  } else {
    @lib.str(submodules) + @lib.str(".") + @lib.str(l)
  }
  @lib.str("Signature components for field ") +
  l +
  (if trace.is_empty() {
    @lib.mt()
  } else {
    @lib.str(" in ") + himsg_print_trace(trace)
  }) +
  @lib.str(" do not match:") +
  @lib.spc() +
  himsg_explain_not_match_error(why) +
  @lib.str(".")
}

///|
fn himsg_explain_label_already_declared(l : String) -> @lib.Pp {
  @lib.str("The label ") + @lib.str(l) + @lib.str(" is already declared.")
}

///|
fn himsg_explain_not_a_functor() -> @lib.Pp {
  @lib.str("Application of a non-functor.")
}

///|
fn himsg_explain_is_a_functor(mp : @kernel.ModPath) -> @lib.Pp {
  himsg_pr_modtype_subpath(true, mp) +
  @lib.str(" not expected to be a functor.")
}

///|
fn himsg_explain_incompatible_module_types(
  mexpr1 : @kernel.GenericModuleBody,
  mexpr2 : @kernel.GenericModuleBody,
) -> @lib.Pp {
  fn get_arg(
    t : @kernel.Functorize[
      @kernel.GenericModuleBody,
      Array[(String, @kernel.StructureFieldBody)],
    ],
  ) -> Int32 {
    match t {
      NoFunctor(_) => 0
      MoreFunctor(_, _, ty) => get_arg(ty) + 1
    }
  }

  let len1 = get_arg(@kernel.mod_type(mexpr1))
  let len2 = get_arg(@kernel.mod_type(mexpr2))
  if len1 != len2 {
    @lib.str("Incompatible module types: module expects ") +
    @lib.int(len2) +
    @lib.str(" arguments, found ") +
    @lib.int(len1) +
    @lib.str(".")
  } else {
    @lib.str("Incompatible module types.")
  }
}

///|
fn himsg_explain_no_such_label(l : String, mp : @kernel.ModPath) -> @lib.Pp {
  @lib.str("No field named ") +
  @lib.str(l) +
  @lib.str(" in ") +
  himsg_pr_modtype_subpath(false, mp) +
  @lib.str(".")
}

///|
fn himsg_explain_not_a_module_label(l : String) -> @lib.Pp {
  @lib.str(l) + @lib.str(" is not the name of a module field.")
}

///|
fn himsg_explain_not_a_constant(l : String) -> @lib.Pp {
  @lib.quote(@lib.str(l)) + @lib.str(" is not a constant.")
}

///|
fn himsg_explain_with_constraint_error(
  err : @kernel.WithConstraintError,
) -> @lib.Pp raise {
  match err {
    WithSignatureMismatch(sig_err) => himsg_explain_not_match_error(sig_err)
    WithCannotConstrainPrimitive => @lib.str("cannot constrain a primitive")
    WithCannotConstrainSymbol => @lib.str("cannot constrain a symbol")
  }
}

///|
fn himsg_explain_incorrect_with_constraint(
  l : String,
  err : @kernel.WithConstraintError,
) -> @lib.Pp raise {
  @lib.str("Incorrect constraint for label ") +
  @lib.quote(@lib.str(l)) +
  @lib.str(": ") +
  himsg_explain_with_constraint_error(err)
}

///|
fn himsg_explain_abstract_module_expected(l : String) -> @lib.Pp {
  @lib.str("The module ") +
  @lib.str(l) +
  @lib.str(" is not abstract.") +
  @lib.strbrk(
    " Only components of abstract modules (from Declare Module) can be changed",
  ) +
  @lib.strbrk(" using the \"with\" construct.")
}

///|
fn himsg_explain_label_missing(l : String, s : String) -> @lib.Pp {
  @lib.str("The field ") +
  @lib.str(l) +
  @lib.str(" is missing in ") +
  @lib.str(s) +
  @lib.str(".")
}

///|
fn himsg_explain_include_restricted_functor(
  mp : @kernel.ModPath,
) -> @lib.Pp raise {
  @lib.str("Cannot include the functor ") +
  himsg_pr_modpath(mp) +
  @lib.strbrk(" since it has a restricted signature. ") +
  @lib.strbrk("You may name first an instance of this functor, and include it.")
}

///|
/// [explain_module_error e]: the message of a module typing error.
pub fn explain_module_error(e : @kernel.ModuleTypingErrorKind) -> @lib.Pp raise {
  match e {
    SignatureMismatch(trace, l, err) =>
      himsg_explain_signature_mismatch(trace, l, err)
    LabelAlreadyDeclared(l) => himsg_explain_label_already_declared(l)
    NotAFunctor => himsg_explain_not_a_functor()
    IsAFunctor(mp) => himsg_explain_is_a_functor(mp)
    IncompatibleModuleTypes(m1, m2) =>
      himsg_explain_incompatible_module_types(m1, m2)
    NoSuchLabel(l, mp) => himsg_explain_no_such_label(l, mp)
    NotAModuleLabel(l) => himsg_explain_not_a_module_label(l)
    NotAConstant(l) => himsg_explain_not_a_constant(l)
    IncorrectWithConstraint(l, err) =>
      himsg_explain_incorrect_with_constraint(l, err)
    AbstractModuleExpected(l) => himsg_explain_abstract_module_expected(l)
    LabelMissing(l, s) => himsg_explain_label_missing(l, s)
    IncludeRestrictedFunctor(mp) => himsg_explain_include_restricted_functor(mp)
  }
}

// Module internalization errors -----------------------------------------------------

///|
/// [explain_module_internalization_error e]
pub fn explain_module_internalization_error(
  e : @interp.ModuleInternalizationErrorKind,
) -> @lib.Pp {
  match e {
    NotAModuleNorModtype(qid) =>
      @library.pr_qualid(qid) + @lib.str(" is not a module or module type.")
    NotAModule(qid) => @library.pr_qualid(qid) + @lib.str(" is not a module.")
    NotAModuleType(qid) =>
      @library.pr_qualid(qid) + @lib.str(" is not a module type.")
    IncorrectWithInModule =>
      @lib.str("The syntax \"with\" is not allowed for modules.")
    IncorrectModuleApplication =>
      @lib.str("Illegal application to a module type.")
  }
}

// Typeclass errors -----------------------------------------------------------------

///|
/// [explain_typeclass_error env sigma e]
pub fn explain_typeclass_error(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  e : @pretyping.TypeclassError,
) -> @lib.Pp raise {
  match e {
    NotAClass(c) =>
      @printing.pr_econstr_env(env, sigma, c) +
      @lib.str(" is not a declared type class.")
    UnboundMethod(cid, { v: id, .. }) =>
      @lib.str("Unbound method name ") +
      @lib.str(id) +
      @lib.spc() +
      @lib.str("of class") +
      @lib.spc() +
      himsg_pr_global(cid) +
      @lib.str(".")
  }
}

// Refiner errors ---------------------------------------------------------------------

///|
/// [explain_refiner_error env sigma e]: the message of a legacy refiner
/// error.
pub fn explain_refiner_error(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  e : @proofs.RefinerErrorKind,
) -> @lib.Pp raise {
  match e {
    UnresolvedBindings(l) =>
      @lib.str("Unable to find an instance for the ") +
      @lib.str(@clib.CString::plural(l.length(), "variable")) +
      @lib.spc() +
      @lib.prlist_with_sep(
        @lib.pr_comma,
        (na : @kernel.Name) => @lib.str(na.to_string()),
        l,
      ) +
      @lib.str(".")
    CannotApply(t, harg) => {
      // OCaml evaluates the operands of [++] right to left
      let pharg = himsg_pr_leconstr_env(env, sigma, harg)
      @lib.str("In refiner, a term of type") +
      @lib.brk(1, 1) +
      himsg_pr_leconstr_env(env, sigma, t) +
      @lib.spc() +
      @lib.str("could not be applied to") +
      @lib.brk(1, 1) +
      pharg +
      @lib.str(".")
    }
    IntroNeedsProduct => @lib.str("Introduction tactics needs products.")
    NonLinearProof(c) =>
      @lib.str("Cannot refine with term") +
      @lib.brk(1, 1) +
      himsg_pr_leconstr_env(env, sigma, c) +
      @lib.spc() +
      @lib.str("because a metavariable has several occurrences.")
    NoSuchHyp(id) => @lib.str("No such hypothesis: ") + @lib.str(id)
  }
}

// Inductive errors ---------------------------------------------------------------------

///|
fn himsg_error_non_strictly_positive(
  env : @kernel.Env,
  c : @kernel.Constr,
  v : @kernel.Constr,
) -> @lib.Pp raise {
  let pc = himsg_pr_lconstr_env(env, @engine.EvarMap::from_env(env), c)
  let pv = himsg_pr_lconstr_env(env, @engine.EvarMap::from_env(env), v)
  @lib.str("Non strictly positive occurrence of ") +
  pv +
  @lib.str(" in") +
  @lib.brk(1, 1) +
  pc +
  @lib.str(".")
}

///|
fn himsg_error_ill_formed_inductive(
  env : @kernel.Env,
  c : @kernel.Constr,
  v : @kernel.Constr,
) -> @lib.Pp raise {
  let pc = himsg_pr_lconstr_env(env, @engine.EvarMap::from_env(env), c)
  let pv = himsg_pr_lconstr_env(env, @engine.EvarMap::from_env(env), v)
  @lib.str("Not enough arguments applied to the ") +
  pv +
  @lib.str(" in") +
  @lib.brk(1, 1) +
  pc +
  @lib.str(".")
}

///|
fn himsg_error_ill_formed_constructor(
  env : @kernel.Env,
  id : String,
  c : @kernel.Constr,
  v : @kernel.Constr,
  nparams : Int32,
  nargs : Int32,
) -> @lib.Pp raise {
  let pv = himsg_pr_lconstr_env(env, @engine.EvarMap::from_env(env), v)
  let is_atomic = @engine.nb_prod(@engine.EvarMap::empty(), c) == 0 // FIXME
  @lib.str("The type of constructor") +
  @lib.brk(1, 1) +
  @lib.str(id) +
  @lib.brk(1, 1) +
  @lib.str("is not valid;") +
  @lib.brk(1, 1) +
  @lib.strbrk(if is_atomic { "it must be " } else { "its conclusion must be " }) +
  pv +
  // warning: because of implicit arguments it is difficult to say which
  // parameters must be explicitly given
  (if nparams != 0 {
    @lib.strbrk(" applied to its ") +
    @lib.str(@clib.CString::plural(nparams, "parameter"))
  } else {
    @lib.mt()
  }) +
  (if nargs != 0 {
    @lib.str(if nparams != 0 { " and" } else { " applied" }) +
    @lib.strbrk(" to some ") +
    @lib.str(@clib.CString::plural(nargs, "argument"))
  } else {
    @lib.mt()
  }) +
  @lib.str(".")
}

///|
fn himsg_pr_ltype_using_barendregt_convention_env(
  env : @kernel.Env,
  c : @kernel.Constr,
) -> @lib.Pp raise {
  // Use goal_concl_style as an approximation of Barendregt's convention (?)
  @lib.quote(
    @printing.pr_ltype_env(
      goal_concl_style=true,
      env,
      @engine.EvarMap::from_env(env),
      c,
    ),
  )
}

///|
fn himsg_error_bad_ind_parameters(
  env : @kernel.Env,
  c : @kernel.Constr,
  n : Int32,
  v1 : @kernel.Constr,
  v2 : @kernel.Constr,
) -> @lib.Pp raise {
  let pc = himsg_pr_ltype_using_barendregt_convention_env(env, c)
  let pv1 = himsg_pr_lconstr_env(env, @engine.EvarMap::from_env(env), v1)
  let pv2 = himsg_pr_lconstr_env(env, @engine.EvarMap::from_env(env), v2)
  @lib.str("Last occurrence of ") +
  pv2 +
  @lib.str(" must have ") +
  pv1 +
  @lib.str(" as ") +
  @lib.pr_nth(n) +
  @lib.str(" argument in") +
  @lib.brk(1, 1) +
  pc +
  @lib.str(".")
}

///|
fn himsg_error_inductive_missing_constraints(
  env : @kernel.Env,
  us : Array[@kernel.Sort],
  ind_univ : @kernel.Sort,
) -> @lib.Pp {
  let sigma = @engine.EvarMap::from_env(env)
  let pr_sort = (u : @kernel.Sort) => {
    @lib.Flags::with_option(
      @pretyping.print_universes,
      u => @printing.pr_sort(sigma, u),
      u,
    )
  }
  @lib.str("Missing universe constraint declared for inductive type:") +
  @lib.spc() +
  @lib.v(
    0,
    @lib.prlist_with_sep(
      @lib.spc,
      u => @lib.hov(0, pr_sort(u) + @lib.str(" <= ") + pr_sort(ind_univ)),
      @list.List(us),
    ),
  )
}

///|
/// [explain_inductive_error env e]: the message of an error of the
/// inductive declaration checker.
pub fn explain_inductive_error(
  env : @kernel.Env,
  e : @kernel.InductiveErrorKind,
) -> @lib.Pp raise {
  match e {
    NonPos(c, v) => himsg_error_non_strictly_positive(env, c, v)
    NotEnoughArgs(c, v) => himsg_error_ill_formed_inductive(env, c, v)
    NotConstructor(id, c, v, n, m) =>
      himsg_error_ill_formed_constructor(env, id, c, v, n, m)
    NonPar(c, n, v1, v2) => himsg_error_bad_ind_parameters(env, c, n, v1, v2)
    SameNamesTypes(id) =>
      @lib.str("The name") +
      @lib.spc() +
      @lib.str(id) +
      @lib.spc() +
      @lib.str("is used more than once.")
    SameNamesConstructors(id) =>
      @lib.str("The constructor name") +
      @lib.spc() +
      @lib.str(id) +
      @lib.spc() +
      @lib.str("is used more than once.")
    SameNamesOverlap(idl) =>
      @lib.strbrk(
        "The following names are used both as type names and constructor ",
      ) +
      @lib.str("names:") +
      @lib.spc() +
      @lib.prlist_with_sep(@lib.pr_comma, @lib.str, @list.List(idl)) +
      @lib.str(".")
    NotAnArity(c) =>
      @lib.str("The type") +
      @lib.spc() +
      himsg_pr_lconstr_env(env, @engine.EvarMap::from_env(env), c) +
      @lib.spc() +
      @lib.str("is not an arity.")
    BadEntry => @lib.str("Bad inductive definition.")
    LargeNonPropInductiveNotInType =>
      @lib.str("Large non-propositional inductive types must be in Type.")
    MissingUnivConstraints(us, ind_univ) =>
      himsg_error_inductive_missing_constraints(env, us, ind_univ)
  }
}

// Primitive errors -----------------------------------------------------------------

///|
/// The [IncompatTypes] case of [explain_incompatible_prim_declarations act
/// x y]. The newer
/// constant/inductive (either coming from Primitive or a Require) may be
/// absent from the nametab as the error got raised while adding it to the
/// safe_env. In that case we can't use nametab printing. There are still
/// cases where the constant/inductive is added separately from its
/// retroknowledge (using Register), so we still try nametab based
/// printing.
fn himsg_explain_incompat_types(
  typ : @kernel.PrimType,
  x : @kernel.Constant,
  y : @kernel.Constant,
) -> @lib.Pp raise {
  let env = @library.Global::env()
  let px = @printing.pr_constant(env, x) catch { _ => x.print() }
  @lib.str("Cannot declare ") +
  px +
  @lib.str(" as primitive ") +
  @lib.str(typ.to_string()) +
  @lib.str(": ") +
  @printing.pr_constant(env, y) +
  @lib.str(" is already declared.")
}

///|
/// The [IncompatInd] case of [explain_incompatible_prim_declarations].
fn himsg_explain_incompat_ind(
  ind : @kernel.PrimInd,
  x : @kernel.Inductive,
  y : @kernel.Inductive,
) -> @lib.Pp raise {
  let env = @library.Global::env()
  let px = @printing.pr_inductive(env, x) catch { _ => x.mind.print() }
  @lib.str("Cannot declare ") +
  px +
  @lib.str(" as primitive ") +
  @lib.str(ind.to_string()) +
  @lib.str(": ") +
  @printing.pr_inductive(env, y) +
  @lib.str(" is already declared.")
}

// Recursion schemes errors -------------------------------------------------------------

///|
/// [explain_recursion_scheme_error env e]
pub fn explain_recursion_scheme_error(
  env : @kernel.Env,
  e : @pretyping.RecursionSchemeErrorKind,
) -> @lib.Pp raise {
  match e {
    NotMutualInScheme(ind, ind_) =>
      @lib.str("The inductive types ") +
      @printing.pr_inductive(env, ind) +
      @lib.spc() +
      @lib.str("and") +
      @lib.spc() +
      @printing.pr_inductive(env, ind_) +
      @lib.spc() +
      @lib.str("are not mutually defined.")
    DuplicateInductiveBlock(ind) =>
      @lib.str("The inductive type ") +
      @printing.pr_inductive(env, ind) +
      @lib.str(" occurs twice.")
  }
}

// Pattern-matching errors ------------------------------------------------------------

///|
fn himsg_explain_bad_pattern(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cstr : @kernel.Constructor,
  ty : @kernel.Constr,
) -> @lib.Pp raise {
  let env = @engine.make_all_name_different(env, sigma)
  let pt = himsg_pr_leconstr_env(env, sigma, ty)
  let pc = @printing.pr_constructor(env, cstr)
  @lib.str("Found the constructor ") +
  pc +
  @lib.brk(1, 1) +
  @lib.str("while matching a term of type ") +
  pt +
  @lib.brk(1, 1) +
  @lib.str("which is not an inductive type.")
}

///|
fn himsg_explain_bad_constructor(
  env : @kernel.Env,
  cstr : @kernel.Constructor,
  ind : @kernel.Inductive,
) -> @lib.Pp raise {
  let pi = @printing.pr_inductive(env, ind)
  let pt = @printing.pr_inductive(env, cstr.ind)
  @lib.str("Found a constructor of inductive type ") +
  pt +
  @lib.brk(1, 1) +
  @lib.str("while a constructor of ") +
  pi +
  @lib.brk(1, 1) +
  @lib.str("is expected.")
}

///|
fn himsg_decline_string(n : Int32, s : String) -> @lib.Pp {
  if n == 0 {
    @lib.str("no ") + @lib.str(s) + @lib.str("s")
  } else if n == 1 {
    @lib.str("1 ") + @lib.str(s)
  } else {
    @lib.int(n) + @lib.str(" ") + @lib.str(s) + @lib.str("s")
  }
}

///|
fn himsg_explain_wrong_numarg_pattern(
  expanded : Bool,
  nargs : Int32,
  expected_nassums : Int32,
  expected_ndecls : Int32,
  pp : @lib.Pp,
) -> @lib.Pp {
  (if expanded {
    @lib.strbrk("Once notations are expanded, the resulting ")
  } else {
    @lib.strbrk("The ")
  }) +
  pp +
  @lib.strbrk(" is expected to be applied to ") +
  himsg_decline_string(expected_nassums, "argument") +
  (if expected_nassums == expected_ndecls {
    @lib.mt()
  } else {
    @lib.strbrk(" (or ") +
    himsg_decline_string(expected_ndecls, "argument") +
    @lib.strbrk(" when including variables for local definitions)")
  }) +
  @lib.strbrk(" while it is actually applied to ") +
  himsg_decline_string(nargs, "argument") +
  @lib.str(".")
}

///|
fn himsg_explain_unused_clause(
  _env : @kernel.Env,
  pats : @list.List[@lib.DAst[@pretyping.CasesPatternR]],
) -> @lib.Pp raise {
  @lib.str("Pattern \"") +
  @lib.hov(
    0,
    himsg_prlist_with_sep(
      @lib.pr_comma,
      p => @printing.pr_cases_pattern(p),
      pats,
    ),
  ) +
  @lib.strbrk("\" is redundant in this clause.")
}

///|
fn himsg_explain_non_exhaustive(
  _env : @kernel.Env,
  pats : @list.List[@lib.DAst[@pretyping.CasesPatternR]],
) -> @lib.Pp raise {
  @lib.str("Non exhaustive pattern-matching: no clause found for ") +
  @lib.str(@clib.CString::plural(pats.length(), "pattern")) +
  @lib.spc() +
  @lib.hov(
    0,
    himsg_prlist_with_sep(
      @lib.pr_comma,
      p => @printing.pr_cases_pattern(p),
      pats,
    ),
  )
}

///|
fn himsg_explain_cannot_infer_predicate(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  typs : Array[(@kernel.Constr, @kernel.Constr)],
) -> @lib.Pp raise {
  let env = @engine.make_all_name_different(env, sigma)
  let pr_branch = (b : (@kernel.Constr, @kernel.Constr)) => {
    let (cstr, typ) = b
    let (cstr, _) = @engine.decompose_app_e(sigma, cstr)
    // OCaml evaluates the operands of [++] right to left
    let ptyp = himsg_pr_leconstr_env(env, sigma, typ)
    @lib.str("For ") +
    himsg_pr_leconstr_env(env, sigma, cstr) +
    @lib.str(": ") +
    ptyp
  }
  @lib.str("Unable to unify the types found in the branches:") +
  @lib.spc() +
  @lib.hov(0, himsg_prlist_with_sep(@lib.fnl, pr_branch, @list.List(typs)))
}

///|
/// [explain_pattern_matching_error env sigma e]
pub fn explain_pattern_matching_error(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  e : @pretyping.PatternMatchingErrorKind,
) -> @lib.Pp raise {
  match e {
    BadPattern(c, t) => himsg_explain_bad_pattern(env, sigma, c, t)
    BadConstructor(c, ind) => himsg_explain_bad_constructor(env, c, ind)
    WrongNumargConstructor(
      cstr~,
      expanded~,
      nargs~,
      expected_nassums~,
      expected_ndecls~,
    ) => {
      let pp = @lib.strbrk("constructor ") +
        @printing.pr_constructor(env, cstr) +
        @lib.strbrk(" (in type ") +
        @printing.pr_inductive(env, cstr.ind) +
        @lib.strbrk(")")
      himsg_explain_wrong_numarg_pattern(
        expanded, nargs, expected_nassums, expected_ndecls, pp,
      )
    }
    WrongNumargInductive(
      ind~,
      expanded~,
      nargs~,
      expected_nassums~,
      expected_ndecls~,
    ) => {
      let pp = @lib.strbrk("inductive type ") + @printing.pr_inductive(env, ind)
      himsg_explain_wrong_numarg_pattern(
        expanded, nargs, expected_nassums, expected_ndecls, pp,
      )
    }
    UnusedClause(tms) => himsg_explain_unused_clause(env, tms)
    NonExhaustive(tms) => himsg_explain_non_exhaustive(env, tms)
    CannotInferPredicate(typs) =>
      himsg_explain_cannot_infer_predicate(env, sigma, typs)
  }
}

///|
fn himsg_explain_reduction_tactic_error(
  e : @pretyping.ReductionTacticErrorKind,
) -> @lib.Pp raise {
  match e {
    InvalidAbstraction(env, sigma, c, (env_, e)) => {
      // OCaml evaluates the operands of [++] right to left
      let pe = explain_type_error(env_, @engine.EvarMap::from_env(env_), e)
      @lib.str("The abstracted term") +
      @lib.spc() +
      @lib.quote(@printing.pr_letype_env(goal_concl_style=true, env, sigma, c)) +
      @lib.spc() +
      @lib.str("is not well typed.") +
      @lib.fnl() +
      pe
    }
  }
}

///|
fn himsg_explain_not_inductive(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @lib.Pp raise {
  // OCaml evaluates the operands of [++] right to left
  let pt = himsg_pr_leconstr_env(env, sigma, t)
  @lib.str("Not an inductive product: ") +
  @printing.pr_ne_context_of(@lib.str("In environment"), env, sigma) +
  @lib.str("the type") +
  @lib.spc() +
  pt +
  @lib.spc() +
  @lib.str("does not reduce to an applied inductive.")
}

///|
fn himsg_explain_prim_token_notation_error(
  kind : String,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  e : @interp.PrimTokenNotationErrorKind,
) -> @lib.Pp raise {
  match e {
    UnexpectedTerm(c) =>
      @lib.strbrk("Unexpected term ") +
      @printing.pr_constr_env(env, sigma, c) +
      @lib.strbrk(" while parsing a " + kind + " notation.")
    UnexpectedNonOptionTerm(c) =>
      @lib.strbrk("Unexpected non-option term ") +
      @printing.pr_constr_env(env, sigma, c) +
      @lib.strbrk(" while parsing a " + kind + " notation.")
  }
}

// Rewrite rules errors -------------------------------------------------------------

///|
/// [error_not_allowed_rewrite_rules symb_or_rule] ([true]: [Symb]).
fn himsg_error_not_allowed_rewrite_rules(symb : Bool) -> @lib.Pp {
  @lib.str(if symb { "Symbol" } else { "Rewrite rule" }) +
  @lib.spc() +
  @lib.strbrk("declaration requires passing the flag ") +
  @lib.strbrk("\"-allow-rewrite-rules\".")
}

// Locating errors ------------------------------------------------------------------

///|
fn himsg_explain_notation_not_reference(
  e : @interp.NotationAsReferenceErrorKind,
) -> @lib.Pp raise {
  match e {
    AmbiguousNotationAsReference(_) => @lib.str("Ambiguous notation.")
    NotationNotReference(env, sigma, ntn, ntns) =>
      match ntns {
        Empty =>
          @lib.str("Unable to interpret ") +
          @lib.quote(@lib.str(ntn)) +
          @lib.str(" as a reference.")
        ntns => {
          let f = (x : (String, @interp.NotationConstr)) => {
            let (df, r) = x
            @lib.str("Notation") +
            @lib.brk(1, 2) +
            @interp.pr_notation_info(
              c => @printing.pr_notation_interpretation_env(env, sigma, c),
              df,
              r,
            )
          }
          @lib.str("Unable to unambiguously interpret ") +
          @lib.quote(@lib.str(ntn)) +
          @lib.str(" as a reference. Found:") +
          @lib.fnl() +
          @lib.v(0, @lib.hov(0, himsg_prlist_with_sep(@lib.spc, f, ntns)))
        }
      }
  }
}
