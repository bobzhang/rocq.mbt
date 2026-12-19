// Helpers needed by src/pretyping that rely on engine-private functions.

///|
/// [EConstr.compare_head_gen_proj env sigma equ eqs eqev eqc' nargs m n]
fn compare_head_gen_proj(
  env : @kernel.Env,
  sigma : EvarMap,
  equ : ((@kernel.GlobRef, Int32)?, @kernel.Instance, @kernel.Instance) -> Bool,
  eqs : (@kernel.Sort, @kernel.Sort) -> Bool,
  eqev : (
    (Int32, @clib.SList[@kernel.Constr]),
    (Int32, @clib.SList[@kernel.Constr]),
  ) -> Bool,
  eqc : (Int32, @kernel.Constr, @kernel.Constr) -> Bool,
  nargs : Int32,
  m : @kernel.Constr,
  n : @kernel.Constr,
) -> Bool {
  let proj_app = (
    p : @kernel.Projection,
    c : @kernel.Constr,
    f : @kernel.Constr,
    args : Array[@kernel.Constr],
  ) => {
    match kind(sigma, f) {
      Const(p2, _) if env.projection_repr_constant(p.repr) == p2 => {
        let npars = p.npars()
        if args.length() == npars + 1 {
          eqc(0, c, args[npars])
        } else {
          false
        }
      }
      _ => false
    }
  }
  match (kind(sigma, m), kind(sigma, n)) {
    (Proj(p, _, c), App(f, args)) | (App(f, args), Proj(p, _, c)) =>
      proj_app(p, c, f, args)
    _ =>
      @kernel.compare_head_gen_leq_with(
        equ,
        eqs,
        eqev,
        eqc,
        eqc,
        nargs,
        kind_nocast(sigma, m),
        kind_nocast(sigma, n),
      )
  }
}

///|
/// [EConstr.eq_constr_universes_proj env sigma m n]: syntactic equality up
/// to universes, identifying a primitive projection with its
/// compatibility constant applied to the parameters and the argument.
pub fn eq_constr_universes_proj(
  env : @kernel.Env,
  sigma : EvarMap,
  m : @kernel.Constr,
  n : @kernel.Constr,
) -> UnivProblemSet? {
  if physical_equal(m, n) {
    return Some(univ_problem_set_empty)
  }
  let cstrs = Ref(univ_problem_set_empty)
  let eq_univs = (refargs, l, l2) => {
    eq_universes(env, sigma, cstrs, CONV, refargs, l, l2)
  }
  let eq_sorts = (s1 : @kernel.Sort, s2 : @kernel.Sort) => {
    let s1 = ESorts::kind(sigma, s1)
    let s2 = ESorts::kind(sigma, s2)
    if s1 != s2 {
      cstrs.val = cstrs.val.add(UEq(s1, s2))
    }
    true
  }
  fn eq_constr2(nargs : Int32, m : @kernel.Constr, n : @kernel.Constr) -> Bool {
    // (not in upstream: deep applications by a loop; two applications are
    // compared by [compare_head_gen_leq_with], the case of projections of
    // [compare_head_gen_proj] being for one projection)
    @kernel.eq_app_spine(
      c => kind_nocast(sigma, c),
      c => kind_nocast(sigma, c),
      true,
      eq_constr2,
      (nargs, m, n) => {
        compare_head_gen_proj(
          env,
          sigma,
          eq_univs,
          eq_sorts,
          (e1, e2) => {
            eq_existential_e(sigma, (a, b) => eq_constr2(0, a, b), e1, e2)
          },
          eq_constr2,
          nargs,
          m,
          n,
        )
      },
      nargs,
      m,
      n,
    )
  }

  if eq_constr2(0, m, n) {
    Some(cstrs.val)
  } else {
    None
  }
}
