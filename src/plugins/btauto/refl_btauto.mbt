// Port of plugins/btauto/refl_btauto.ml (+ refl_btauto.mli): the [btauto]
// tactic, a reflexive decision procedure for boolean equalities. The goal
// [tl = tr :> bool] is reified into two formulas over an environment of
// atoms, the conclusion is changed to [eval env fl = eval env fr], the
// soundness lemma of Stdlib's Btauto theory is applied, the remaining
// goal is normalised (VM compute, [@tactics.normalise_vm_in_concl]), and
// it is closed by
// reflexivity or a counterexample is printed.
//
// Deviations:
// - The submodules are namespaces: [RocqList] and [RocqPositive] are empty
//   enums, [Env.t] is the struct [BtEnv], [Bool.t] the enum [BtBool] (the
//   name [Bool] is MoonBit's) and [Btauto] an empty enum; the module-level
//   values ([RocqList._nil], [Bool.trueb], [Btauto.f_var], ...), thunks
//   upstream ([bt_lib_constr n] returns [fun () -> ...], forced by
//   [bt_force] or [lapp]), are functions of no argument, and [Btauto.tac]
//   is the function [Btauto::tac()].
// - [Env.ConstrHashtbl] ([Hashtbl.Make (Termops.ConstrData)]) is a
//   [@hashmap.HashMap] keyed by a wrapper whose [Hash] and [Eq] are
//   [ConstrData.hash] and [ConstrData.equal]; it is only looked up and
//   folded into a list sorted by the indices, so its iteration order is not
//   observable.
// - Evaluation order: OCaml evaluates the arguments of constructors and
//   functions and the elements of arrays right to left. [Bool.quote] numbers
//   the atoms in the order they are first met, which is observable (the
//   order of the counterexample): [Andb (aux args.(0), aux args.(1))]
//   quotes [args.(1)] first, [Ifb (aux arg, aux b0, aux b1)] quotes the
//   second branch, then the first, then the scrutinee. The constructions of
//   terms ([lapp c [|..|]], [convert], [RocqList.of_list], [reify]) build
//   the arguments right to left before forcing the head (a missing
//   registered reference is reported in the same order).
// - [CList.firstn] ([Failure "firstn"]) is the private [bt_firstn];
//   [invalid_arg "to_list"] is [@clib.InvalidArgument("to_list")].
// - The message of the counterexample is lazy upstream ([Pp.t Lazy.t] of
//   [FailError]); here it is a memoised closure. An error raised while
//   computing it (an ill-formed witness: [Invalid_argument "to_list"],
//   [Failure "firstn"]), which escapes from [CErrors.print] upstream, is
//   printed in its place ([FailError]'s message cannot raise).
// - [Proofview.tclZERO ~info:(Exninfo.reify ())] drops the exception info.

///|
/// [bt_lib_constr n ()]
fn bt_lib_constr(n : String) -> @kernel.Constr raise {
  let r = @library.lib_ref(n)
  @engine.constr_of_monomorphic_global(@library.Global::env(), r)
}

///|
/// [decomp_term sigma c] ([Constr.kind] of the term without outer casts:
/// [@kernel.Constr] is its own view)
fn decomp_term(sigma : @engine.EvarMap, c : @kernel.Constr) -> @kernel.Constr {
  @engine.strip_outer_cast(sigma, c)
}

///|
/// [lapp c v]: [v] is evaluated by the caller, then [c] is forced.
fn lapp(
  c : () -> @kernel.Constr raise,
  v : Array[@kernel.Constr],
) -> @kernel.Constr raise {
  @kernel.mk_app(c(), v)
}

///|
/// [(===)]: [Constr.equal].
fn bt_eq(c1 : @kernel.Constr, c2 : @kernel.Constr) -> Bool {
  @kernel.eq_constr(c1, c2)
}

// RocqList

///|
/// [module RocqList]
priv enum RocqList {}

///|
/// [RocqList._nil]
fn RocqList::nil_() -> @kernel.Constr raise {
  bt_lib_constr("core.list.nil")
}

///|
/// [RocqList._cons]
fn RocqList::cons_() -> @kernel.Constr raise {
  bt_lib_constr("core.list.cons")
}

///|
/// [RocqList.cons ty h t]
fn RocqList::cons(
  ty : @kernel.Constr,
  h : @kernel.Constr,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  lapp(() => RocqList::cons_(), [ty, h, t])
}

///|
/// [RocqList.nil ty]
fn RocqList::nil(ty : @kernel.Constr) -> @kernel.Constr raise {
  lapp(() => RocqList::nil_(), [ty])
}

///|
/// [RocqList.of_list ty l]
fn RocqList::of_list(
  ty : @kernel.Constr,
  l : @list.List[@kernel.Constr],
) -> @kernel.Constr raise {
  match l {
    Empty => RocqList::nil(ty)
    More(t, tail=q) => {
      let q = RocqList::of_list(ty, q)
      RocqList::cons(ty, t, q)
    }
  }
}

// RocqPositive

///|
/// [module RocqPositive]
priv enum RocqPositive {}

///|
/// [RocqPositive._xH]
fn RocqPositive::xh() -> @kernel.Constr raise {
  bt_lib_constr("num.pos.xH")
}

///|
/// [RocqPositive._xO]
fn RocqPositive::xo() -> @kernel.Constr raise {
  bt_lib_constr("num.pos.xO")
}

///|
/// [RocqPositive._xI]
fn RocqPositive::xi() -> @kernel.Constr raise {
  bt_lib_constr("num.pos.xI")
}

///|
/// [RocqPositive.of_int n]: a Rocq positive from an int
fn RocqPositive::of_int(n : Int32) -> @kernel.Constr raise {
  if n <= 1 {
    RocqPositive::xh()
  } else {
    let ans = RocqPositive::of_int(n / 2)
    if n % 2 == 0 {
      lapp(() => RocqPositive::xo(), [ans])
    } else {
      lapp(() => RocqPositive::xi(), [ans])
    }
  }
}

// Env

///|
/// A key of [Env.ConstrHashtbl]: terms compared with [ConstrData.equal].
priv struct BtConstrKey {
  c : @kernel.Constr
}

///|
impl Eq for BtConstrKey with fn equal(self, other) {
  @engine.ConstrData::equal(self.c, other.c)
}

///|
impl Hash for BtConstrKey with fn hash_combine(self, hasher) {
  hasher.combine_int(@engine.ConstrData::hash(self.c))
}

///|
/// [Env.t]: the atoms met so far, with their index, and the next index.
priv struct BtEnv {
  tbl : @hashmap.HashMap[BtConstrKey, Int32]
  off : Ref[Int32]
}

///|
/// [Env.add env t]: the index of the atom [t], added if new.
fn BtEnv::add(self : BtEnv, t : @kernel.Constr) -> Int32 {
  let key = { c: t, }
  match self.tbl.get(key) {
    Some(i) => i
    None => {
      let i = self.off.val
      self.tbl.set(key, i)
      self.off.val = self.off.val + 1
      i
    }
  }
}

///|
/// [Env.empty ()]
fn BtEnv::empty() -> BtEnv {
  { tbl: @hashmap.HashMap([], capacity=16), off: Ref(1), }
}

///|
/// [Env.to_list env]: the atoms, ordered by their index.
fn BtEnv::to_list(self : BtEnv) -> @list.List[@kernel.Constr] {
  // we need to get an ordered list
  let l = []
  for key, i in self.tbl {
    l.push((i, key.c))
  }
  l.sort_by((p1, p2) => p1.0.compare(p2.0))
  @list.List(l.map(p => p.1))
}

// Bool

///|
/// [Bool.t]: boolean formulas.
priv enum BtBool {
  Var(Int32)
  Const(Bool)
  Andb(BtBool, BtBool)
  Orb(BtBool, BtBool)
  Xorb(BtBool, BtBool)
  Negb(BtBool)
  Ifb(BtBool, BtBool, BtBool)
}

///|
/// [Bool.ind ()]
fn BtBool::ind() -> @kernel.Inductive raise {
  @library.dest_ind_ref(@library.lib_ref("core.bool.type"))
}

///|
/// [Bool.typ]
fn BtBool::typ() -> @kernel.Constr raise {
  bt_lib_constr("core.bool.type")
}

///|
/// [Bool.trueb]
fn BtBool::trueb() -> @kernel.Constr raise {
  bt_lib_constr("core.bool.true")
}

///|
/// [Bool.falseb]
fn BtBool::falseb() -> @kernel.Constr raise {
  bt_lib_constr("core.bool.false")
}

///|
/// [Bool.andb]
fn BtBool::andb() -> @kernel.Constr raise {
  bt_lib_constr("core.bool.andb")
}

///|
/// [Bool.orb]
fn BtBool::orb() -> @kernel.Constr raise {
  bt_lib_constr("core.bool.orb")
}

///|
/// [Bool.xorb]
fn BtBool::xorb() -> @kernel.Constr raise {
  bt_lib_constr("core.bool.xorb")
}

///|
/// [Bool.negb]
fn BtBool::negb() -> @kernel.Constr raise {
  bt_lib_constr("core.bool.negb")
}

///|
/// The constants recognised by [Bool.quote].
priv struct BtQuoteConsts {
  trueb : @kernel.Constr
  falseb : @kernel.Constr
  andb : @kernel.Constr
  orb : @kernel.Constr
  xorb : @kernel.Constr
  negb : @kernel.Constr
}

///|
/// [aux] of [Bool.quote].
fn BtBool::quote_aux(
  k : BtQuoteConsts,
  env : BtEnv,
  genv : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> BtBool raise {
  ignore(genv)
  let aux = (c : @kernel.Constr) => BtBool::quote_aux(k, env, genv, sigma, c)
  match decomp_term(sigma, c) {
    App(head, args) =>
      if bt_eq(head, k.andb) && args.length() == 2 {
        let b1 = aux(args[1])
        Andb(aux(args[0]), b1)
      } else if bt_eq(head, k.orb) && args.length() == 2 {
        let b1 = aux(args[1])
        Orb(aux(args[0]), b1)
      } else if bt_eq(head, k.xorb) && args.length() == 2 {
        let b1 = aux(args[1])
        Xorb(aux(args[0]), b1)
      } else if bt_eq(head, k.negb) && args.length() == 1 {
        Negb(aux(args[0]))
      } else {
        Var(env.add(c))
      }
    Case(info, _, _, _, _, arg, pats) => {
      let is_bool = {
        let i = info.ind
        // [Environ.QInd.equal genv]: structural equality
        i == BtBool::ind()
      }
      if is_bool {
        // [pats.(1)], evaluated first, raises [Invalid_argument] when
        // [core.bool.type] is registered to an inductive with fewer than
        // two constructors
        if pats.length() < 2 {
          raise @clib.InvalidArgument("index out of bounds")
        }
        let b2 = aux(pats[1].body)
        let b1 = aux(pats[0].body)
        Ifb(aux(arg), b1, b2)
      } else {
        Var(env.add(c))
      }
    }
    _ =>
      if bt_eq(c, k.falseb) {
        Const(false)
      } else if bt_eq(c, k.trueb) {
        Const(true)
      } else {
        Var(env.add(c))
      }
  }
}

///|
/// [Bool.quote env genv sigma c]
fn BtBool::quote(
  env : BtEnv,
  genv : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> BtBool raise {
  let trueb = BtBool::trueb()
  let falseb = BtBool::falseb()
  let andb = BtBool::andb()
  let orb = BtBool::orb()
  let xorb = BtBool::xorb()
  let negb = BtBool::negb()
  BtBool::quote_aux(
    { trueb, falseb, andb, orb, xorb, negb, },
    env,
    genv,
    sigma,
    c,
  )
}

// Btauto

///|
/// [module Btauto]
pub enum Btauto {}

///|
/// [Btauto.eq]
fn Btauto::eq() -> @kernel.Constr raise {
  bt_lib_constr("core.eq.type")
}

///|
/// [Btauto.f_var]
fn Btauto::f_var() -> @kernel.Constr raise {
  bt_lib_constr("plugins.btauto.f_var")
}

///|
/// [Btauto.f_btm]
fn Btauto::f_btm() -> @kernel.Constr raise {
  bt_lib_constr("plugins.btauto.f_btm")
}

///|
/// [Btauto.f_top]
fn Btauto::f_top() -> @kernel.Constr raise {
  bt_lib_constr("plugins.btauto.f_top")
}

///|
/// [Btauto.f_cnj]
fn Btauto::f_cnj() -> @kernel.Constr raise {
  bt_lib_constr("plugins.btauto.f_cnj")
}

///|
/// [Btauto.f_dsj]
fn Btauto::f_dsj() -> @kernel.Constr raise {
  bt_lib_constr("plugins.btauto.f_dsj")
}

///|
/// [Btauto.f_neg]
fn Btauto::f_neg() -> @kernel.Constr raise {
  bt_lib_constr("plugins.btauto.f_neg")
}

///|
/// [Btauto.f_xor]
fn Btauto::f_xor() -> @kernel.Constr raise {
  bt_lib_constr("plugins.btauto.f_xor")
}

///|
/// [Btauto.f_ifb]
fn Btauto::f_ifb() -> @kernel.Constr raise {
  bt_lib_constr("plugins.btauto.f_ifb")
}

///|
/// [Btauto.eval]
fn Btauto::eval() -> @kernel.Constr raise {
  bt_lib_constr("plugins.btauto.eval")
}

///|
/// [Btauto.witness]
fn Btauto::witness() -> @kernel.Constr raise {
  bt_lib_constr("plugins.btauto.witness")
}

///|
/// [Btauto.soundness]
fn Btauto::soundness() -> @kernel.Constr raise {
  bt_lib_constr("plugins.btauto.soundness")
}

///|
/// [Btauto.convert]: the Rocq formula of a quoted formula.
fn Btauto::convert(b : BtBool) -> @kernel.Constr raise {
  match b {
    Var(n) => {
      let p = RocqPositive::of_int(n)
      lapp(() => Btauto::f_var(), [p])
    }
    Const(true) => Btauto::f_top()
    Const(false) => Btauto::f_btm()
    Andb(b1, b2) => {
      let c2 = Btauto::convert(b2)
      let c1 = Btauto::convert(b1)
      lapp(() => Btauto::f_cnj(), [c1, c2])
    }
    Orb(b1, b2) => {
      let c2 = Btauto::convert(b2)
      let c1 = Btauto::convert(b1)
      lapp(() => Btauto::f_dsj(), [c1, c2])
    }
    Negb(b) => {
      let c = Btauto::convert(b)
      lapp(() => Btauto::f_neg(), [c])
    }
    Xorb(b1, b2) => {
      let c2 = Btauto::convert(b2)
      let c1 = Btauto::convert(b1)
      lapp(() => Btauto::f_xor(), [c1, c2])
    }
    Ifb(b1, b2, b3) => {
      let c3 = Btauto::convert(b3)
      let c2 = Btauto::convert(b2)
      let c1 = Btauto::convert(b1)
      lapp(() => Btauto::f_ifb(), [c1, c2, c3])
    }
  }
}

///|
/// [Btauto.convert_env env]: the Rocq list of the atoms.
fn Btauto::convert_env(
  env : @list.List[@kernel.Constr],
) -> @kernel.Constr raise {
  RocqList::of_list(BtBool::typ(), env)
}

///|
/// [Btauto.reify env t]: [eval env t].
fn Btauto::reify(
  env : @list.List[@kernel.Constr],
  t : BtBool,
) -> @kernel.Constr raise {
  let ct = Btauto::convert(t)
  let cenv = Btauto::convert_env(env)
  lapp(() => Btauto::eval(), [cenv, ct])
}

///|
/// [CList.firstn n l]
fn[A] bt_firstn(n : Int32, l : @list.List[A]) -> @list.List[A] raise Failure {
  let acc = []
  let mut l = l
  for i = n; i > 0; i = i - 1 {
    match l {
      More(h, tail=t) => {
        acc.push(h)
        l = t
      }
      Empty => raise Failure("firstn")
    }
  }
  @list.List(acc)
}

///|
/// [to_list] of [print_counterexample]: the booleans of a Rocq list.
fn bt_to_list(
  sigma : @engine.EvarMap,
  l : @kernel.Constr,
) -> @list.List[Bool] raise {
  match decomp_term(sigma, l) {
    App(c, _) if bt_eq(c, RocqList::nil_()) => @list.List([])
    App(c, [_, h, t]) if bt_eq(c, RocqList::cons_()) =>
      if bt_eq(h, BtBool::trueb()) {
        bt_to_list(sigma, t).prepend(true)
      } else if bt_eq(h, BtBool::falseb()) {
        bt_to_list(sigma, t).prepend(false)
      } else {
        raise @clib.InvalidArgument("to_list")
      }
    _ => raise @clib.InvalidArgument("to_list")
  }
}

///|
/// [concat sep l] of [print_counterexample]
fn bt_concat(sep : @lib.Pp, l : @list.List[@lib.Pp]) -> @lib.Pp {
  match l {
    Empty => @lib.mt()
    More(h, tail=t) => {
      let mut acc = @lib.mt()
      for x in t.rev() {
        acc = sep + x + acc
      }
      h + acc
    }
  }
}

///|
/// [Btauto.print_counterexample env sigma p penv] (the message)
fn Btauto::print_counterexample_msg(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : @kernel.Constr,
  penv : @list.List[@kernel.Constr],
) -> @lib.Pp raise {
  let var_ = lapp(() => Btauto::witness(), [p])
  // Compute an assignment that dissatisfies the goal
  let (redfun, _) = @tactics.reduction_of_red_expr(env, CbvVm(None))
  let (_, var_) = redfun(env, sigma, var_)
  let var_ = bt_to_list(sigma, var_)
  let len = var_.length()
  let penv = bt_firstn(len, penv)
  // [List.combine penv var] (same lengths)
  let assign = {
    let vs = var_.to_array()
    penv.to_array().mapi((i, key) => (key, vs[i]))
  }
  let map_msg = (kv : (@kernel.Constr, Bool)) => {
    let (key, v) = kv
    let b = @lib.bool(v)
    let term = @printing.pr_constr_env(env, sigma, key)
    term + @lib.spc() + @lib.str(":=") + @lib.spc() + b
  }
  let assign = {
    let msgs = []
    for kv in assign {
      msgs.push(map_msg(kv))
    }
    @list.List(msgs)
  }
  let l = @lib.str("[") +
    bt_concat(@lib.str(";") + @lib.spc(), assign) +
    @lib.str("]")
  @lib.str("Not a tautology:") + @lib.spc() + l
}

///|
/// [Btauto.print_counterexample p penv]: fails with the counterexample of
/// the goal [p = ..] (computed when the message is printed).
fn Btauto::print_counterexample(
  p : @kernel.Constr,
  penv : @list.List[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let cache : Ref[@lib.Pp?] = Ref(None)
    let msg = () => {
      match cache.val {
        Some(m) => m
        None => {
          let m = Btauto::print_counterexample_msg(env, sigma, p, penv) catch {
            e => @lib.CErrors::print(e)
          }
          cache.val = Some(m)
          m
        }
      }
    }
    @engine.tcl_zero(@tactics.FailError(0, msg))
  })
}

///|
/// [Btauto.try_unification env]
fn Btauto::try_unification(
  env : @list.List[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let concl = gl.concl()
    let eq = Btauto::eq()
    let t = decomp_term(gl.sigma(), concl)
    match t {
      App(c, [_typ, p, _]) if bt_eq(c, eq) =>
        // should be an equality [@eq poly ?p (Cst false)]
        @tactics.tcl_orelse0(
          @tactics.reflexivity(),
          Btauto::print_counterexample(p, env),
        )
      _ => {
        let msg = @lib.str("Btauto: Internal error")
        @tactics.tcl_fail(msg)
      }
    }
  })
}

///|
/// [Btauto.tac]: the tactic [btauto].
pub fn Btauto::tac() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let concl = gl.concl()
    let genv = gl.env()
    let sigma = gl.sigma()
    let eq = Btauto::eq()
    let bool = BtBool::typ()
    let t = decomp_term(sigma, concl)
    match t {
      App(c, [typ, tl, tr]) if bt_eq(typ, bool) && bt_eq(c, eq) => {
        let env = BtEnv::empty()
        let fl = BtBool::quote(env, genv, sigma, tl)
        let fr = BtBool::quote(env, genv, sigma, tr)
        let env = env.to_list()
        let fl = Btauto::reify(env, fl)
        let fr = Btauto::reify(env, fr)
        let changed_gl = @kernel.mk_app(c, [typ, fl, fr])
        let try_unif = Btauto::try_unification(env)
        let apply_soundness = @tactics.apply(Btauto::soundness())
        @tactics.tcl_thenlist(
          @list.List([
            @tactics.change_concl(changed_gl),
            apply_soundness,
            @tactics.normalise_vm_in_concl(),
            try_unif,
          ]),
        )
      }
      _ => {
        let msg = @lib.str("Cannot recognize a boolean equality")
        @tactics.tcl_fail(msg)
      }
    }
  })
}
