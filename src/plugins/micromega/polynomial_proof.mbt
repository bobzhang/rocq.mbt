// Port of plugins/micromega/polynomial.ml (+ polynomial.mli), part 2: the
// module [ProofFormat] (proof format of the proof-generating procedures,
// used for proofs over Z, Q and R).
//
// Deviations:
// - [ProofFormat.prf_rule] is [PrfRule], [ProofFormat.proof] is [Proof]
//   (their constructors keep their names; [Proof::Done] and
//   [Proof::ExProof] are qualified where another type has a constructor of
//   the same name), [ProofFormat.Env] is [ProofFormatEnv]; the functions are
//   methods of the namespace [ProofFormat].
// - [PrfRuleMap] is [@sorted_map.SortedMap[PrfRule, _]]: [PrfRule]'s
//   [Compare] is [OrdPrfRule.compare] (strings compared bytewise).
// - [Env]'s [failwith] and [cmpl_prf_rule]'s "Cuts should already be
//   compiled" are [Failure]s; the [Not_found] of [MonT.retrieve] (through
//   [LinPoly]) and [IMap.find] ([proof_of_farkas]) is [@clib.NotFound]: the
//   functions are [raise].
// - [mul_cst_proof]'s [assert false] (impossible sign) is an [abort].
// - Right-to-left evaluation is kept where it is observable: [dev_prf_rule]
//   develops the right operand of [AddPrf] first (it may register
//   monomials), and the compilation functions compile the right components
//   first (which error is raised first).
// - [cmpl_pol_z]'s handler prints the exception with [Show] of [Error]
//   instead of [Printexc.to_string].

///|
/// [ProofFormat.prf_rule]
pub(all) enum PrfRule {
  Annot(String, PrfRule)
  Hyp(Int32)
  Def(Int32)
  Ref(Int32)
  Cst(@zarith.Q)
  Zero
  Square(Vect)
  MulC(Vect, PrfRule)
  Gcd(@bigint.BigInt, PrfRule)
  MulPrf(PrfRule, PrfRule)
  AddPrf(PrfRule, PrfRule)
  CutPrf(PrfRule)
  LetPrf(PrfRule, PrfRule)
}

///|
/// [ProofFormat.proof]
pub(all) enum Proof {
  Done
  Step(Int32, PrfRule, Proof)
  Split(Int32, Vect, Proof, Proof)
  Enum(Int32, PrfRule, Vect, PrfRule, @list.List[Proof])
  ExProof(Int32, Int32, Int32, Int32, Int32, Int32, Proof) // x = z - t, z >= 0, t >= 0
}

///|
/// [ProofFormat]
pub enum ProofFormat {}

///|
/// [ProofFormat.output_prf_rule]
pub fn ProofFormat::output_prf_rule(
  o : StringBuilder,
  p : PrfRule,
) -> Unit raise @clib.NotFound {
  match p {
    Annot(s, p) => {
      o.write_string("(")
      ProofFormat::output_prf_rule(o, p)
      o.write_string(")@" + s)
    }
    Hyp(i) => o.write_string("Hyp \{i}")
    Def(i) => o.write_string("Def \{i}")
    Ref(i) => o.write_string("Ref \{i}")
    LetPrf(p1, p2) => {
      o.write_string("Let (")
      ProofFormat::output_prf_rule(o, p1)
      o.write_string(") in ")
      ProofFormat::output_prf_rule(o, p2)
    }
    Cst(c) => o.write_string("Cst " + c.to_string())
    Zero => o.write_string("Zero")
    Square(s) => {
      let p = LinPoly::pol_of_linpol(s)
      o.write_string("(")
      Poly::pp(o, p)
      o.write_string(")^2")
    }
    MulC(p, pr) => {
      let p = LinPoly::pol_of_linpol(p)
      o.write_string("(")
      Poly::pp(o, p)
      o.write_string(") * (")
      ProofFormat::output_prf_rule(o, pr)
      o.write_string(")")
    }
    MulPrf(p1, p2) => {
      o.write_string("(")
      ProofFormat::output_prf_rule(o, p1)
      o.write_string(") * (")
      ProofFormat::output_prf_rule(o, p2)
      o.write_string(")")
    }
    AddPrf(p1, p2) => {
      ProofFormat::output_prf_rule(o, p1)
      o.write_string(" + ")
      ProofFormat::output_prf_rule(o, p2)
    }
    CutPrf(p) => {
      o.write_string("[")
      ProofFormat::output_prf_rule(o, p)
      o.write_string("]")
    }
    Gcd(c, p) => {
      o.write_string("(")
      ProofFormat::output_prf_rule(o, p)
      o.write_string(")/" + @zarith.z_to_string(c))
    }
  }
}

///|
/// [ProofFormat.output_proof]
pub fn ProofFormat::output_proof(
  o : StringBuilder,
  p : Proof,
) -> Unit raise @clib.NotFound {
  match p {
    Done => o.write_string(".")
    Step(i, p, pf) => {
      o.write_string("\{i}:= ")
      ProofFormat::output_prf_rule(o, p)
      o.write_string("\n ; ")
      ProofFormat::output_proof(o, pf)
    }
    Split(i, v, p1, p2) => {
      o.write_string("\{i}:=")
      Vect::pp(o, v)
      o.write_string(" ; { ")
      ProofFormat::output_proof(o, p1)
      o.write_string(" } { ")
      ProofFormat::output_proof(o, p2)
      o.write_string(" }")
    }
    Enum(i, p1, v, p2, pl) => {
      o.write_string("\{i}{")
      ProofFormat::output_prf_rule(o, p1)
      o.write_string("<=")
      Vect::pp(o, v)
      o.write_string("<=")
      ProofFormat::output_prf_rule(o, p2)
      o.write_string("}")
      @micromega_core.pp_list(";", ProofFormat::output_proof, o, pl)
    }
    ExProof(i, j, k, x, z, t, pr) => {
      o.write_string(
        "\{i} := \{x} = \{z} - \{t} ; \{j} := \{z} >= 0 ; \{k} := \{t} >= 0 ; ",
      )
      ProofFormat::output_proof(o, pr)
    }
  }
}

///|
/// [OrdPrfRule.id_of_constr]
fn polynomial_id_of_constr(p : PrfRule) -> Int32 {
  match p {
    Annot(_) => 0
    Hyp(_) => 1
    Def(_) => 2
    Ref(_) => 3
    Cst(_) => 4
    Zero => 5
    Square(_) => 6
    MulC(_) => 7
    Gcd(_) => 8
    MulPrf(_) => 9
    AddPrf(_) => 10
    CutPrf(_) => 11
    LetPrf(_) => 12
  }
}

///|
/// [OrdPrfRule.compare]
pub fn PrfRule::compare(p1 : PrfRule, p2 : PrfRule) -> Int32 {
  fn cmp_pair(c1 : Int32, x2 : PrfRule, y2 : PrfRule) -> Int32 {
    if c1 == 0 {
      PrfRule::compare(x2, y2)
    } else {
      c1
    }
  }

  match (p1, p2) {
    (Annot(s1, p1), Annot(s2, p2)) =>
      if s1 == s2 {
        PrfRule::compare(p1, p2)
      } else {
        @clib.CString::compare(s1, s2)
      }
    (Hyp(i), Hyp(j)) => i.compare(j)
    (Def(i), Def(j)) => i.compare(j)
    (Ref(i), Ref(j)) => i.compare(j)
    (Cst(n), Cst(m)) => n.compare(m)
    (Zero, Zero) => 0
    (Square(v1), Square(v2)) => Vect::compare(v1, v2)
    (MulC(v1, p1), MulC(v2, p2)) => cmp_pair(Vect::compare(v1, v2), p1, p2)
    (Gcd(b1, p1), Gcd(b2, p2)) => cmp_pair(@zarith.z_compare(b1, b2), p1, p2)
    (MulPrf(p1, q1), MulPrf(p2, q2)) =>
      cmp_pair(PrfRule::compare(p1, p2), q1, q2)
    (AddPrf(p1, q1), AddPrf(p2, q2)) =>
      cmp_pair(PrfRule::compare(p1, p2), q1, q2)
    (CutPrf(p), CutPrf(pp)) => PrfRule::compare(p, pp)
    (LetPrf(p1, q1), LetPrf(p2, q2)) =>
      cmp_pair(PrfRule::compare(p1, p2), q1, q2)
    (_, _) => polynomial_id_of_constr(p1).compare(polynomial_id_of_constr(p2))
  }
}

///|
pub impl Eq for PrfRule with fn equal(self, other) {
  PrfRule::compare(self, other) == 0
}

///|
pub impl Compare for PrfRule with fn compare(self, other) {
  PrfRule::compare(self, other)
}

///|
pub impl Show for PrfRule with fn output(self, logger) {
  let o = StringBuilder()
  ProofFormat::output_prf_rule(o, self) catch {
    _ => o.write_string("<unprintable>")
  }
  logger.write_string(o.to_string())
}

///|
pub impl Show for Proof with fn output(self, logger) {
  let o = StringBuilder()
  ProofFormat::output_proof(o, self) catch {
    _ => o.write_string("<unprintable>")
  }
  logger.write_string(o.to_string())
}

///|
/// [ProofFormat.pr_size]
pub fn ProofFormat::pr_size(p : PrfRule) -> @zarith.Q {
  match p {
    Annot(_, p) => ProofFormat::pr_size(p)
    Zero | Square(_) => @zarith.Q::zero()
    Hyp(_) => @zarith.Q::one()
    Def(_) => @zarith.Q::one()
    Ref(_) => @zarith.Q::one()
    Cst(n) => n
    Gcd(i, p) => ProofFormat::pr_size(p) / @zarith.Q::of_bigint(i)
    MulPrf(p1, p2) | AddPrf(p1, p2) | LetPrf(p1, p2) =>
      ProofFormat::pr_size(p1) + ProofFormat::pr_size(p2)
    CutPrf(p) => ProofFormat::pr_size(p)
    MulC(_, p) => ProofFormat::pr_size(p)
  }
}

///|
/// [pr_unit]
fn ProofFormat::pr_unit(p : PrfRule) -> Bool {
  match p {
    Annot(_, p) => ProofFormat::pr_unit(p)
    Zero | Square(_) => true
    Hyp(_) => true
    Def(_) => true
    Cst(_) => true
    _ => false
  }
}

///|
/// [pr_rule_max_hyp]
fn ProofFormat::pr_rule_max_hyp(p : PrfRule) -> Int32 {
  match p {
    Annot(_, p) => ProofFormat::pr_rule_max_hyp(p)
    Hyp(i) => i
    Def(_) => -1
    Ref(_) => -1
    Cst(_) | Zero | Square(_) => -1
    MulC(_, p) | CutPrf(p) | Gcd(_, p) => ProofFormat::pr_rule_max_hyp(p)
    MulPrf(p1, p2) | AddPrf(p1, p2) | LetPrf(p1, p2) => {
      let a = ProofFormat::pr_rule_max_hyp(p1)
      let b = ProofFormat::pr_rule_max_hyp(p2)
      if a >= b {
        a
      } else {
        b
      }
    }
  }
}

///|
fn polynomial_imax(a : Int32, b : Int32) -> Int32 {
  if a >= b {
    a
  } else {
    b
  }
}

///|
/// [pr_rule_max_def] (as upstream, [Annot] is looked through with
/// [pr_rule_max_hyp])
fn ProofFormat::pr_rule_max_def(p : PrfRule) -> Int32 {
  match p {
    Annot(_, p) => ProofFormat::pr_rule_max_hyp(p)
    Hyp(_) => -1
    Def(i) => i
    Ref(_) => -1
    Cst(_) | Zero | Square(_) => -1
    MulC(_, p) | CutPrf(p) | Gcd(_, p) => ProofFormat::pr_rule_max_def(p)
    MulPrf(p1, p2) | AddPrf(p1, p2) | LetPrf(p1, p2) =>
      polynomial_imax(
        ProofFormat::pr_rule_max_def(p1),
        ProofFormat::pr_rule_max_def(p2),
      )
  }
}

///|
/// [proof_max_def]
fn ProofFormat::proof_max_def(p : Proof) -> Int32 {
  match p {
    Done => -1
    Step(i, pr, prf) =>
      polynomial_imax(
        i,
        polynomial_imax(
          ProofFormat::pr_rule_max_def(pr),
          ProofFormat::proof_max_def(prf),
        ),
      )
    Split(i, _, p1, p2) =>
      polynomial_imax(
        i,
        polynomial_imax(
          ProofFormat::proof_max_def(p1),
          ProofFormat::proof_max_def(p2),
        ),
      )
    Enum(i, p1, _, p2, l) => {
      let m = polynomial_imax(
        ProofFormat::pr_rule_max_def(p1),
        ProofFormat::pr_rule_max_def(p2),
      )
      l.fold(init=polynomial_imax(i, m), (i, prf) => {
        polynomial_imax(i, ProofFormat::proof_max_def(prf))
      })
    }
    ExProof(i, j, k, _, _, _, prf) =>
      polynomial_imax(
        polynomial_imax(polynomial_imax(i, j), k),
        ProofFormat::proof_max_def(prf),
      )
  }
}

///|
/// The inner [pr_rule_def_cut m id p]: gives an explicit [id] to cut rules.
fn ProofFormat::pr_rule_def_cut_rec(
  m : @sorted_map.SortedMap[PrfRule, Int32],
  id : Int32,
  p : PrfRule,
) -> (
  @list.List[(Int32, PrfRule)],
  @sorted_map.SortedMap[PrfRule, Int32],
  Int32,
  PrfRule,
) {
  match p {
    Annot(_, p) => ProofFormat::pr_rule_def_cut_rec(m, id, p)
    MulC(p, prf) => {
      let (bds, m, idp, prfp) = ProofFormat::pr_rule_def_cut_rec(m, id, prf)
      (bds, m, idp, MulC(p, prfp))
    }
    MulPrf(p1, p2) => {
      let (bds1, m, id, p1) = ProofFormat::pr_rule_def_cut_rec(m, id, p1)
      let (bds2, m, id, p2) = ProofFormat::pr_rule_def_cut_rec(m, id, p2)
      (bds2.concat(bds1), m, id, MulPrf(p1, p2))
    }
    AddPrf(p1, p2) => {
      let (bds1, m, id, p1) = ProofFormat::pr_rule_def_cut_rec(m, id, p1)
      let (bds2, m, id, p2) = ProofFormat::pr_rule_def_cut_rec(m, id, p2)
      (bds2.concat(bds1), m, id, AddPrf(p1, p2))
    }
    LetPrf(p1, p2) => {
      let (bds1, m, id, p1) = ProofFormat::pr_rule_def_cut_rec(m, id, p1)
      let (bds2, m, id, p2) = ProofFormat::pr_rule_def_cut_rec(m, id, p2)
      (bds2.concat(bds1), m, id, LetPrf(p1, p2))
    }
    CutPrf(p) | Gcd(_, p) => {
      let (bds, m, id, p) = ProofFormat::pr_rule_def_cut_rec(m, id, p)
      match m.get(p) {
        Some(idp) => (bds, m, id, Def(idp))
        None => {
          let m = m.insert(p, id)
          (bds.prepend((id, p)), m, id + 1, Def(id))
        }
      }
    }
    Square(_) | Cst(_) | Def(_) | Hyp(_) | Ref(_) | Zero =>
      (@list.List([]), m, id, p)
  }
}

///|
/// [pr_rule_def_cut m id p] (does not define top-level cuts)
fn ProofFormat::pr_rule_def_cut(
  m : @sorted_map.SortedMap[PrfRule, Int32],
  id : Int32,
  p : PrfRule,
) -> (
  @list.List[(Int32, PrfRule)],
  @sorted_map.SortedMap[PrfRule, Int32],
  Int32,
  PrfRule,
) {
  match p {
    CutPrf(p) => {
      let (bds, m, ids, pp) = ProofFormat::pr_rule_def_cut_rec(m, id, p)
      (bds, m, ids, CutPrf(pp))
    }
    p => ProofFormat::pr_rule_def_cut_rec(m, id, p)
  }
}

///|
/// [implicit_cut]
fn ProofFormat::implicit_cut(p : PrfRule) -> PrfRule {
  match p {
    CutPrf(p) => ProofFormat::implicit_cut(p)
    _ => p
  }
}

///|
/// [pr_rule_collect_defs]
fn ProofFormat::pr_rule_collect_defs(
  pr : PrfRule,
) -> @sorted_set.SortedSet[Int32] {
  match pr {
    Annot(_, pr) => ProofFormat::pr_rule_collect_defs(pr)
    Def(i) => @sorted_set.SortedSet::singleton(i)
    Hyp(_) => @sorted_set.SortedSet::empty()
    Ref(_) => @sorted_set.SortedSet::empty()
    Cst(_) | Zero | Square(_) => @sorted_set.SortedSet::empty()
    MulC(_, pr) | Gcd(_, pr) | CutPrf(pr) =>
      ProofFormat::pr_rule_collect_defs(pr)
    MulPrf(p1, p2) | AddPrf(p1, p2) | LetPrf(p1, p2) =>
      ProofFormat::pr_rule_collect_defs(p1).union(
        ProofFormat::pr_rule_collect_defs(p2),
      )
  }
}

///|
/// [ProofFormat.add_proof]
pub fn ProofFormat::add_proof(x : PrfRule, y : PrfRule) -> PrfRule {
  match (x, y) {
    (Zero, p) | (p, Zero) => p
    _ => AddPrf(x, y)
  }
}

///|
/// [ProofFormat.mul_cst_proof]
pub fn ProofFormat::mul_cst_proof(c : @zarith.Q, p : PrfRule) -> PrfRule {
  match p {
    Annot(s, p) => Annot(s, ProofFormat::mul_cst_proof(c, p))
    MulC(v, pp) => MulC(Vect::mul(c, v), pp)
    _ =>
      match c.sign() {
        0 => Zero // This is likely to be a bug
        -1 => MulC(LinPoly::constant(c), p) // [p] should represent an equality
        1 => if @zarith.Q::one().equal(c) { p } else { MulPrf(Cst(c), p) }
        _ => abort("assert false")
      }
  }
}

///|
/// [sMulC]
fn ProofFormat::smulc(v : Vect, p : PrfRule) -> PrfRule {
  let (c, vp) = Vect::decomp_cst(v)
  if Vect::is_null(vp) {
    ProofFormat::mul_cst_proof(c, p)
  } else {
    MulC(v, p)
  }
}

///|
/// [ProofFormat.mul_proof]
pub fn ProofFormat::mul_proof(p1 : PrfRule, p2 : PrfRule) -> PrfRule {
  match (p1, p2) {
    (Zero, _) | (_, Zero) => Zero
    (Cst(c), p) | (p, Cst(c)) => ProofFormat::mul_cst_proof(c, p)
    (_, _) => MulPrf(p1, p2)
  }
}

///|
/// [prf_rule_of_map]
fn ProofFormat::prf_rule_of_map(
  m : @sorted_map.SortedMap[PrfRule, Vect],
) -> PrfRule {
  m.fold(init=Zero, (acc, k, v) => {
    ProofFormat::add_proof(ProofFormat::smulc(v, k), acc)
  })
}

///|
/// [dev_prf_rule]
fn ProofFormat::dev_prf_rule(
  p : PrfRule,
) -> @sorted_map.SortedMap[PrfRule, Vect] raise @clib.NotFound {
  match p {
    Annot(_, p) => ProofFormat::dev_prf_rule(p)
    Hyp(_) | Def(_) | Ref(_) | Cst(_) | Zero | Square(_) =>
      @sorted_map.SortedMap::singleton(p, LinPoly::constant(@zarith.Q::one()))
    MulC(v, p) =>
      polynomial_map_map(
        v1 => LinPoly::product(v, v1),
        ProofFormat::dev_prf_rule(p),
      )
    AddPrf(p1, p2) => {
      // right-to-left evaluation of the arguments of [merge]
      let d2 = ProofFormat::dev_prf_rule(p2)
      let d1 = ProofFormat::dev_prf_rule(p1)
      polynomial_map_merge(
        (_, o1, o2) => {
          match (o1, o2) {
            (None, None) => None
            (None, Some(v)) | (Some(v), None) => Some(v)
            (Some(v1), Some(v2)) => Some(LinPoly::addition(v1, v2))
          }
        },
        d1,
        d2,
      )
    }
    MulPrf(p1, p2) => {
      let p1p = ProofFormat::dev_prf_rule(p1)
      let p2p = ProofFormat::dev_prf_rule(p2)
      let p1pp = ProofFormat::prf_rule_of_map(p1p)
      let p2pp = ProofFormat::prf_rule_of_map(p2p)
      match p1pp {
        Cst(c) => polynomial_map_map(v1 => Vect::mul(c, v1), p2p)
        _ =>
          @sorted_map.SortedMap::singleton(
            MulPrf(p1pp, p2pp),
            LinPoly::constant(@zarith.Q::one()),
          )
      }
    }
    Gcd(c, p) =>
      @sorted_map.SortedMap::singleton(
        Gcd(c, ProofFormat::prf_rule_of_map(ProofFormat::dev_prf_rule(p))),
        LinPoly::constant(@zarith.Q::one()),
      )
    CutPrf(p) =>
      @sorted_map.SortedMap::singleton(
        CutPrf(ProofFormat::prf_rule_of_map(ProofFormat::dev_prf_rule(p))),
        LinPoly::constant(@zarith.Q::one()),
      )
    LetPrf(p1, p2) => {
      let p1p = ProofFormat::dev_prf_rule(p1)
      let p2p = ProofFormat::dev_prf_rule(p2)
      let p1pp = ProofFormat::prf_rule_of_map(p1p)
      let p2pp = ProofFormat::prf_rule_of_map(p2p)
      @sorted_map.SortedMap::singleton(
        LetPrf(p1pp, p2pp),
        LinPoly::constant(@zarith.Q::one()),
      )
    }
  }
}

///|
/// [simplify_prf_rule]
fn ProofFormat::simplify_prf_rule(p : PrfRule) -> PrfRule raise @clib.NotFound {
  ProofFormat::prf_rule_of_map(ProofFormat::dev_prf_rule(p))
}

///|
/// [ProofFormat.simplify_proof p] removes proof steps that are never
/// re-used.
pub fn ProofFormat::simplify_proof(
  p : Proof,
) -> (Proof, @sorted_set.SortedSet[Int32]) {
  match p {
    Done => (Done, @sorted_set.SortedSet::empty())
    Step(i, pr, Done) => (p, ProofFormat::pr_rule_collect_defs(pr).insert(i))
    Step(i, pr, prf) => {
      let (prfp, hyps) = ProofFormat::simplify_proof(prf)
      if !hyps.contains(i) {
        (prfp, hyps)
      } else {
        (
          Step(i, pr, prfp),
          ProofFormat::pr_rule_collect_defs(pr).union(hyps).insert(i),
        )
      }
    }
    Split(i, v, p1, p2) => {
      let (p1, h1) = ProofFormat::simplify_proof(p1)
      let (p2, h2) = ProofFormat::simplify_proof(p2)
      if !h1.contains(i) {
        (p1, h1) // Should not have computed p2
      } else if !h2.contains(i) {
        (p2, h2)
      } else {
        (Split(i, v, p1, p2), h1.union(h2).insert(i))
      }
    }
    Enum(i, p1, v, p2, pl) => {
      let (pl, hl) = pl.map(ProofFormat::simplify_proof).unzip()
      let hyps = hl.fold(init=@sorted_set.SortedSet::empty(), (a, b) => {
        a.union(b)
      })
      (
        Enum(i, p1, v, p2, pl),
        ProofFormat::pr_rule_collect_defs(p1)
        .union(ProofFormat::pr_rule_collect_defs(p2))
        .union(hyps)
        .insert(i),
      )
    }
    ExProof(i, j, k, x, z, t, prf) => {
      let (prfp, hyps) = ProofFormat::simplify_proof(prf)
      if !hyps.contains(i) && !hyps.contains(j) && !hyps.contains(k) {
        (prfp, hyps)
      } else {
        (ExProof(i, j, k, x, z, t, prfp), hyps.insert(k).insert(j).insert(i))
      }
    }
  }
}

///|
/// The inner [normalise_proof id prf]
fn ProofFormat::normalise_proof_rec(
  id : Int32,
  prf : Proof,
) -> (Int32, Proof) raise @clib.NotFound {
  match prf {
    Done => (id, Done)
    Step(i, Gcd(_, p), Done) =>
      ProofFormat::normalise_proof_rec(id, Step(i, p, Done))
    Step(i, p, prf) => {
      let (bds, _, id, pp) = ProofFormat::pr_rule_def_cut(
        @sorted_map.SortedMap::empty(),
        id,
        ProofFormat::simplify_prf_rule(p),
      )
      let (id, prf) = ProofFormat::normalise_proof_rec(id, prf)
      let prf = bds.fold(init=Step(i, pp, prf), (acc, ip) => {
        Step(ip.0, CutPrf(ip.1), acc)
      })
      (id, prf)
    }
    Split(i, v, p1, p2) => {
      let (id, p1) = ProofFormat::normalise_proof_rec(id, p1)
      let (id, p2) = ProofFormat::normalise_proof_rec(id, p2)
      (id, Split(i, v, p1, p2))
    }
    ExProof(i, j, k, x, z, t, prf) => {
      let (id, prf) = ProofFormat::normalise_proof_rec(id, prf)
      (id, ExProof(i, j, k, x, z, t, prf))
    }
    Enum(i, p1, v, p2, pl) => {
      // Why do I have top-level cuts ?
      let (bds1, m, id, p1p) = ProofFormat::pr_rule_def_cut(
        @sorted_map.SortedMap::empty(),
        id,
        ProofFormat::implicit_cut(p1),
      )
      let (bds2, _, id, p2p) = ProofFormat::pr_rule_def_cut(
        m,
        id,
        ProofFormat::implicit_cut(p2),
      )
      let (ids, prfs) = pl
        .map(p => ProofFormat::normalise_proof_rec(id, p))
        .unzip()
      (
        ids.fold(init=0, polynomial_imax),
        bds2
        .concat(bds1)
        .fold(init=Enum(i, p1p, v, p2p, prfs), (acc, ip) => {
          Step(ip.0, CutPrf(ip.1), acc)
        }),
      )
    }
  }
}

///|
/// [ProofFormat.normalise_proof]
pub fn ProofFormat::normalise_proof(
  id : Int32,
  prf : Proof,
) -> (Int32, Proof) raise @clib.NotFound {
  let prf = ProofFormat::simplify_proof(prf).0
  let res = ProofFormat::normalise_proof_rec(id, prf)
  if polynomial_debug {
    let o = StringBuilder()
    o.write_string("normalise_proof ")
    ProofFormat::output_proof(o, prf)
    o.write_string(" -> ")
    ProofFormat::output_proof(o, res.1)
    vect_printf(o.to_string())
  }
  res
}

///|
/// [ProofFormat.proof_of_farkas env vect]
pub fn ProofFormat::proof_of_farkas(
  env : @sorted_map.SortedMap[Int32, PrfRule],
  vect : Vect,
) -> PrfRule raise @clib.NotFound {
  Vect::fold(
    (prf, x, n) => {
      let px = match env.get(x) {
        Some(p) => p
        None => raise @clib.NotFound
      }
      ProofFormat::add_proof(ProofFormat::mul_cst_proof(n, px), prf)
    },
    Zero,
    vect,
  )
}

///|
/// [ProofFormat.Env.t]: environments are of the form refs @ defs @ hyps
pub struct ProofFormatEnv {
  lref : Int32
  ndefs : Int32 // Size of ldefs
  ldefs : @sorted_map.SortedMap[Int32, Int32]
  nhyps : Int32
}

///|
/// [Env.push_ref]
fn ProofFormatEnv::push_ref(e : ProofFormatEnv) -> ProofFormatEnv {
  { ..e, lref: e.lref + 1, }
}

///|
/// [Env.push_def]
fn ProofFormatEnv::push_def(
  i : Int32,
  e : ProofFormatEnv,
) -> ProofFormatEnv raise Failure {
  if e.lref != 0 {
    raise Failure("Cannot push def")
  }
  { ..e, ndefs: e.ndefs + 1, ldefs: e.ldefs.insert(i, e.ndefs), }
}

///|
/// [ProofFormat.Env.make]
pub fn ProofFormatEnv::make(n : Int32) -> ProofFormatEnv {
  { nhyps: n, ndefs: 0, lref: 0, ldefs: @sorted_map.SortedMap::empty(), }
}

///|
/// [Env.id_of_def]
fn ProofFormatEnv::id_of_def(
  def : Int32,
  e : ProofFormatEnv,
) -> Int32 raise Failure {
  match e.ldefs.get(def) {
    Some(pos) => e.lref + (e.ndefs - pos - 1)
    None => raise Failure("Cannot find def")
  }
}

///|
/// [Env.id_of_hyp]
fn ProofFormatEnv::id_of_hyp(
  h : Int32,
  e : ProofFormatEnv,
) -> Int32 raise Failure {
  if 0 <= h && h < e.nhyps {
    e.lref + e.ndefs + h
  } else {
    raise Failure("Cannot find hyp")
  }
}

///|
/// [ProofFormat.cmpl_prf_rule norm cst env prf]
pub fn[A] ProofFormat::cmpl_prf_rule(
  norm : (@micromega_core.PExpr[A]) -> @micromega_core.Pol[A],
  cst : (@zarith.Q) -> A,
  env : ProofFormatEnv,
  prf : PrfRule,
) -> @micromega_core.Psatz[A] raise {
  fn cmpl(env : ProofFormatEnv, p : PrfRule) -> @micromega_core.Psatz[A] raise {
    match p {
      Annot(_, p) => cmpl(env, p)
      Ref(i) => @micromega_core.PsatzIn(@micromega_core.CamlToCoq::nat(i))
      Hyp(h) =>
        @micromega_core.PsatzIn(
          @micromega_core.CamlToCoq::nat(ProofFormatEnv::id_of_hyp(h, env)),
        )
      Def(d) =>
        @micromega_core.PsatzIn(
          @micromega_core.CamlToCoq::nat(ProofFormatEnv::id_of_def(d, env)),
        )
      Cst(i) => @micromega_core.PsatzC(cst(i))
      Zero => @micromega_core.PsatzZ
      MulPrf(p1, p2) => {
        let c2 = cmpl(env, p2)
        let c1 = cmpl(env, p1)
        @micromega_core.PsatzMulE(c1, c2)
      }
      AddPrf(p1, p2) => {
        let c2 = cmpl(env, p2)
        let c1 = cmpl(env, p1)
        @micromega_core.PsatzAdd(c1, c2)
      }
      LetPrf(p1, p2) => {
        let c2 = cmpl(ProofFormatEnv::push_ref(env), p2)
        let c1 = cmpl(env, p1)
        @micromega_core.PsatzLet(c1, c2)
      }
      MulC(lp, p) => {
        let lp = norm(LinPoly::rocq_poly_of_linpol(cst, lp))
        @micromega_core.PsatzMulC(lp, cmpl(env, p))
      }
      Square(lp) =>
        @micromega_core.PsatzSquare(norm(LinPoly::rocq_poly_of_linpol(cst, lp)))
      _ => raise Failure("Cuts should already be compiled")
    }
  }

  cmpl(env, prf)
}

///|
/// [cmpl_prf_rule_z]
fn ProofFormat::cmpl_prf_rule_z(
  env : ProofFormatEnv,
  r : PrfRule,
) -> @micromega_core.Psatz[@micromega_core.Z] raise {
  ProofFormat::cmpl_prf_rule(
    @micromega_core.norm_z,
    x => @micromega_core.CamlToCoq::bigint(x.num()),
    env,
    r,
  )
}

///|
/// [cmpl_pol_z]
fn ProofFormat::cmpl_pol_z(
  lp : Vect,
) -> @micromega_core.Pol[@micromega_core.Z] raise {
  let cst = (x : @zarith.Q) => @micromega_core.CamlToCoq::bigint(x.num())
  try @micromega_core.norm_z(LinPoly::rocq_poly_of_linpol(cst, lp)) catch {
    @clib.NotFound as x => {
      let e : Error = x
      vect_printf("cmpl_pol_z \{e} " + vect_sprint(LinPoly::pp, lp) + "\n")
      raise x
    }
  } noraise {
    p => p
  }
}

///|
/// [cmpl_proof]
fn ProofFormat::cmpl_proof(
  env : ProofFormatEnv,
  prf : Proof,
) -> @micromega_core.ZArithProof raise {
  match prf {
    Done => @micromega_core.DoneProof
    Step(i, p, prf) =>
      match p {
        CutPrf(pp) => {
          let rest = ProofFormat::cmpl_proof(
            ProofFormatEnv::push_def(i, env),
            prf,
          )
          @micromega_core.CutProof(ProofFormat::cmpl_prf_rule_z(env, pp), rest)
        }
        _ => {
          let rest = ProofFormat::cmpl_proof(
            ProofFormatEnv::push_def(i, env),
            prf,
          )
          @micromega_core.RatProof(ProofFormat::cmpl_prf_rule_z(env, p), rest)
        }
      }
    Split(i, v, p1, p2) => {
      let c2 = ProofFormat::cmpl_proof(ProofFormatEnv::push_def(i, env), p2)
      let c1 = ProofFormat::cmpl_proof(ProofFormatEnv::push_def(i, env), p1)
      @micromega_core.SplitProof(ProofFormat::cmpl_pol_z(v), c1, c2)
    }
    Enum(i, p1, _, p2, l) => {
      let envp = ProofFormatEnv::push_def(i, env)
      let cl = l.map(p => ProofFormat::cmpl_proof(envp, p))
      let c2 = ProofFormat::cmpl_prf_rule_z(env, p2)
      let c1 = ProofFormat::cmpl_prf_rule_z(env, p1)
      @micromega_core.EnumProof(c1, c2, cl)
    }
    ExProof(i, j, k, x, _, _, prf) => {
      let rest = ProofFormat::cmpl_proof(
        ProofFormatEnv::push_def(
          i,
          ProofFormatEnv::push_def(j, ProofFormatEnv::push_def(k, env)),
        ),
        prf,
      )
      @micromega_core.ExProof(@micromega_core.CamlToCoq::positive(x), rest)
    }
  }
}

///|
/// [ProofFormat.compile_proof env prf]
pub fn ProofFormat::compile_proof(
  env : ProofFormatEnv,
  prf : Proof,
) -> @micromega_core.ZArithProof raise {
  let id = 1 + ProofFormat::proof_max_def(prf)
  let (_, prf) = ProofFormat::normalise_proof(id, prf)
  ProofFormat::cmpl_proof(env, prf)
}
