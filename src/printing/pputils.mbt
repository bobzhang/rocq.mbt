// Port of printing/pputils.ml: printing of located objects (with the
// comments of beautification mode) and of generic arguments.
//
// Deviations:
// * [Loc.located] is the pair [(@lib.Loc?, A)]; [pr_located] and [pr_ast]
//   are error-polymorphic in the printer they apply.
// * [beautify_comments] is a [Ref] of a [@list.List].
// * Matching on the witness of a generic argument ([ListArg wit -> ...])
//   is [GenericArgument::view] (see src/pretyping/genarg.mbt); the
//   components are re-injected as generic arguments of the component types,
//   as OCaml's [in_gen (rawwit wit) x].
// * The optional [?level] argument is the MoonBit optional [level?].

///|
/// [beautify_comments]: the comments of the current command, with their
/// positions (set by the beautifier).
pub let beautify_comments : Ref[@list.List[((Int, Int), String)]] = Ref(
  @list.List([]),
)

///|
/// [extract_comments pos]: take all comments that terminate before [pos],
/// or begin exactly at [pos] (used to print comments attached after an
/// expression).
pub fn extract_comments(pos : Int) -> @list.List[String] {
  let is_before = (c : ((Int, Int), String)) => {
    let ((b, e), _) = c
    e <= pos || pos == b
  }
  let before = []
  let after = []
  for c in beautify_comments.val {
    if is_before(c) {
      before.push(c)
    } else {
      after.push(c)
    }
  }
  beautify_comments.val = @list.List(after)
  // [List.rev_map snd before]
  let res = []
  for i = before.length() - 1; i >= 0; i = i - 1 {
    res.push(before[i].1)
  }
  @list.List(res)
}

///|
/// [pr_located pr (loc, x)]: prints [x] surrounded by the comments of its
/// location.
pub fn[A] pr_located(
  pr : (A) -> @lib.Pp raise?,
  lx : (@lib.Loc?, A),
) -> @lib.Pp raise? {
  let (loc, x) = lx
  match loc {
    Some(loc) => {
      let (b, e) = loc.unloc()
      // Side-effect: order matters
      let before = @lib.comment(extract_comments(b))
      let x = pr(x)
      let after = @lib.comment(extract_comments(e))
      before + x + after
    }
    None => pr(x)
  }
}

///|
/// [pr_ast pr { loc; v }]
pub fn[A] pr_ast(
  pr : (A) -> @lib.Pp raise?,
  a : @lib.CAst[A],
) -> @lib.Pp raise? {
  pr_located(pr, (a.loc, a.v))
}

///|
/// [Names.Id.print]
fn pr_ident(id : String) -> @lib.Pp {
  @lib.str(id)
}

///|
/// [Names.Name.print]
fn pr_name(na : @kernel.Name) -> @lib.Pp {
  match na {
    Anonymous => @lib.str("_")
    Name(id) => pr_ident(id)
  }
}

///|
/// [pr_lident]
pub fn pr_lident(lid : @lib.CAst[String]) -> @lib.Pp {
  pr_ast(pr_ident, lid)
}

///|
/// [pr_lname]
pub fn pr_lname(lna : @lib.CAst[@kernel.Name]) -> @lib.Pp {
  pr_ast(pr_name, lna)
}

///|
/// [pr_or_var]
pub fn[A] pr_or_var(
  pr : (A) -> @lib.Pp raise?,
  x : @pretyping.OrVar[A],
) -> @lib.Pp raise? {
  match x {
    ArgArg(x) => pr(x)
    ArgVar(id) => pr_lident(id)
  }
}

///|
/// [pr_or_by_notation]
pub fn[A] pr_or_by_notation(
  f : (A) -> @lib.Pp raise?,
  x : @interp.OrByNotation[A],
) -> @lib.Pp raise? {
  match x.v {
    AN(v) => f(v)
    ByNotation((s, sc)) =>
      @lib.qs(s) + @lib.pr_opt(sc => @lib.str("%") + @lib.str(sc), sc)
  }
}

///|
fn hov_if_not_empty(n : Int, p : @lib.Pp) -> @lib.Pp {
  if @lib.ismt(p) {
    p
  } else {
    @lib.hov(n, p)
  }
}

///|
/// [pr_raw_generic env sigma ?level arg]
pub fn pr_raw_generic(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  level? : @interp.EntryRelativeLevel,
  arg : @pretyping.GenericArgument[@pretyping.RLevel],
) -> @lib.Pp raise {
  match arg.view() {
    GAList(_, x) => {
      let map = (x : @pretyping.GenericArgument[@pretyping.RLevel]) => pr_raw_generic(
        env,
        sigma,
        level?,
        x,
      )
      let ans = pr_sequence_r(map, x)
      hov_if_not_empty(0, ans)
    }
    GAOpt(_, x) => {
      let ans = match x {
        None => @lib.mt()
        Some(x) => pr_raw_generic(env, sigma, level?, x)
      }
      hov_if_not_empty(0, ans)
    }
    GAPair(p, q) =>
      hov_if_not_empty(
        0,
        pr_sequence_r(
          (x : @pretyping.GenericArgument[@pretyping.RLevel]) => pr_raw_generic(
            env,
            sigma,
            level?,
            x,
          ),
          @list.List([p, q]),
        ),
      )
    GAExtra(_) =>
      match generic_raw_print(arg) {
        PrinterBasic(pp) => pp(env, sigma)
        PrinterNeedsLevel({ default_already_surrounded, printer, .. }) => {
          let level = match level {
            Some(l) => l
            None => default_already_surrounded
          }
          printer(env, sigma, level)
        }
      }
  }
}

///|
/// [pr_glb_generic env sigma ?level arg]
pub fn pr_glb_generic(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  level? : @interp.EntryRelativeLevel,
  arg : @pretyping.GenericArgument[@pretyping.GLevel],
) -> @lib.Pp raise {
  match arg.view() {
    GAList(_, x) => {
      let map = (x : @pretyping.GenericArgument[@pretyping.GLevel]) => pr_glb_generic(
        env,
        sigma,
        level?,
        x,
      )
      let ans = pr_sequence_r(map, x)
      hov_if_not_empty(0, ans)
    }
    GAOpt(_, x) => {
      let ans = match x {
        None => @lib.mt()
        Some(x) => pr_glb_generic(env, sigma, level?, x)
      }
      hov_if_not_empty(0, ans)
    }
    GAPair(p, q) => {
      let ans = pr_sequence_r(
        (x : @pretyping.GenericArgument[@pretyping.GLevel]) => pr_glb_generic(
          env,
          sigma,
          level?,
          x,
        ),
        @list.List([p, q]),
      )
      hov_if_not_empty(0, ans)
    }
    GAExtra(_) =>
      match generic_glb_print(arg) {
        PrinterBasic(pp) => pp(env, sigma)
        PrinterNeedsLevel({ default_already_surrounded, printer, .. }) => {
          let level = match level {
            Some(l) => l
            None => default_already_surrounded
          }
          printer(env, sigma, level)
        }
      }
  }
}
