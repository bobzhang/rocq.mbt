// Port of vernac/opaques.ml: tables of opaque proof terms.
//
// We store opaque proof terms apart from the rest of the environment. This
// way, we can quickly load a first half of a .vo file without these opaque
// terms, and access them only when a specific command (e.g. Print or Print
// Assumptions) needs it.
//
// Deviations:
// - [Opaqueproof.opaque_handle] is [@kernel.OpaqueHandle] (an [Int]);
//   [Opaqueproof.HandleMap] is a [@sorted_map.SortedMap] on handles (same
//   increasing order). [Opaqueproof.opaque_proofterm] ([Constr.t * unit
//   delayed_universes]) is [(@kernel.Constr, @kernel.DelayedUniverses)]: the
//   kernel's [DelayedUniverses] is not parameterised, so the monomorphic
//   case [PrivateMonomorphic ()] is [PrivateMonomorphic(empty_context_set)].
// - ['a const_entry_body] is [Future[((Constr, ContextSet), A)]]
//   ([Entries.proof_output]).
// - The submodule [Summary] is the namespace [OpaquesSummary] (its [t] is
//   [OpaquesTable]); [opaque_result] is [OpaqueResult]; [opaque_disk] is
//   [OpaqueDisk].
// - [get_current_opaque]/[get_current_constraints] return [None] for
//   [@library.NotFound] raised while forcing the certificate too, as the
//   OCaml [try ... with Not_found] covers the forcing.
// - [assert] failures and [Option.get] on [None] abort.

///|
/// ['a const_entry_body]
pub type ConstEntryBody[A] = Future[((@kernel.Constr, @kernel.ContextSet), A)]

///|
let opq_skip_qed_typecheck : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Skip", "Qed", "Typecheck"],
  value=false,
) catch {
  e =>
    abort(
      "Opaques: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
/// An entry of the table of opaque terms. The boolean of [OpaqueValue] is
/// [true] when the kernel did not type the proof.
pub(all) enum OpaqueResult {
  OpaqueCertif(Future[@kernel.OpaqueCertificate])
  OpaqueValue((@kernel.Constr, @kernel.DelayedUniverses), Bool)
}

///|
/// The proof stored for a certificate, and whether it was admitted.
fn opq_proof_of_certificate(
  cert : @kernel.OpaqueCertificate,
) -> ((@kernel.Constr, @kernel.DelayedUniverses), Bool) {
  let (c, ctx, unchecked) = @kernel.repr_certificate(cert)
  let ctx : @kernel.DelayedUniverses = match ctx {
    PrivateMonomorphic(_) => PrivateMonomorphic(@kernel.empty_context_set)
    PrivatePolymorphic(_) as ctx => ctx
  }
  ((c, ctx), unchecked)
}

///|
/// [Opaques.Summary.t]
struct OpaquesTable {
  map : @sorted_map.SortedMap[@kernel.OpaqueHandle, OpaqueResult]
}

///|
/// Current table of opaque terms.
let opq_state : Ref[@sorted_map.SortedMap[@kernel.OpaqueHandle, OpaqueResult]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
/// [Opaques.Summary]
pub enum OpaquesSummary {}

///|
pub fn OpaquesSummary::init() -> Unit {
  opq_state.val = @sorted_map.SortedMap::empty()
}

///|
pub fn OpaquesSummary::freeze() -> OpaquesTable {
  { map: opq_state.val, }
}

///|
pub fn OpaquesSummary::unfreeze(s : OpaquesTable) -> Unit {
  opq_state.val = s.map
}

///|
/// Force the certificate of every entry that is not already filled and
/// whose UUID is not in [except], filling the corresponding hole in the
/// global environment. Entries keep the computation that computed their
/// certificate.
pub fn OpaquesSummary::join(
  except~ : @sorted_set.SortedSet[FutureUUID] = @sorted_set.SortedSet::empty(),
) -> Unit raise {
  for i, pf in opq_state.val {
    match pf {
      OpaqueValue(_, _) => ()
      OpaqueCertif(cert) =>
        if except.contains(cert.uuid()) {
          ()
        } else if @kernel.is_filled_opaque(i, @library.Global::safe_env()) {
          guard cert.is_over() else {
            abort("Opaques.Summary.join: filled opaque with a pending proof")
          }
        } else {
          // Little belly dance to preserve the fix_exn wrapper around filling
          cert.chain(cert => @library.Global::fill_opaque(cert)).force()
        }
    }
  }
}

///|
/// Same as [join], and then replace each joined certificate by the proof
/// term it certifies, the projection [get_current_opaque] already performs
/// on read. Entries skipped through [except] keep theirs.
/// [get_current_constraints] and the map returned by [dump] only report
/// certificates, so neither sees an inlined entry any more.
pub fn OpaquesSummary::inline(
  except~ : @sorted_set.SortedSet[FutureUUID] = @sorted_set.SortedSet::empty(),
) -> Unit raise {
  OpaquesSummary::join(except~)
  let mut m = opq_state.val
  for i, pf in opq_state.val {
    match pf {
      OpaqueValue(_, _) => ()
      OpaqueCertif(cert) =>
        if !except.contains(cert.uuid()) {
          let c = match cert.peek_val() {
            Some(c) => c
            None => abort("Opaques.Summary.inline: Option.get")
          }
          let (p, b) = opq_proof_of_certificate(c)
          m = m.insert(i, OpaqueValue(p, b))
        }
    }
  }
  opq_state.val = m
}

///|
/// A table of opaque proofs. Each entry also records whether the kernel did
/// not check the proof.
struct OpaqueDisk {
  table : Array[((@kernel.Constr, @kernel.DelayedUniverses), Bool)?]
}

///|
/// The number of entries of the table.
pub fn OpaqueDisk::length(self : OpaqueDisk) -> Int32 {
  self.table.length()
}

///|
pub fn get_opaque_disk(
  i : @kernel.OpaqueHandle,
  t : OpaqueDisk,
) -> ((@kernel.Constr, @kernel.DelayedUniverses), Bool)? {
  guard 0 <= i && i < t.table.length() else {
    abort("Opaques.get_opaque_disk: handle out of bounds")
  }
  t.table[i]
}

///|
/// When the [Skip Qed Typecheck] flag is on, the kernel does not check the
/// proof, and the table records it as not checked.
pub fn declare_defined_opaque(
  feedback_id? : @lib.Stateid,
  i : @kernel.OpaqueHandle,
  body : ConstEntryBody[@kernel.PrivateConstants],
) -> Unit raise {
  // Note that the environment in which the variable is checked it the one
  // when the thunk is evaluated, not the one where this function is called.
  // It does not matter because the former must be an extension of the
  // latter or otherwise the call to Safe_typing would throw an anomaly.
  let admit = (opq_skip_qed_typecheck.get)()
  let proof = body.chain(fn(be) raise {
    let (body, eff) = be
    let cert = @kernel.check_opaque(
      admit~,
      @library.Global::safe_env(),
      i,
      (body, eff),
    )
    match feedback_id {
      Some(id) => @lib.Feedback::feedback(Complete, id~)
      None => ()
    }
    cert
  })
  // If the proof is already computed we fill it eagerly
  match proof.peek_val() {
    None => ()
    Some(cert) => @library.Global::fill_opaque(cert)
  }
  let proof = OpaqueCertif(proof)
  guard !opq_state.val.contains(i) else {
    abort("Opaques.declare_defined_opaque: handle already declared")
  }
  opq_state.val = opq_state.val.insert(i, proof)
}

///|
pub fn declare_private_opaque(exported : @kernel.ExportedOpaque) -> Unit {
  let (i, pf) = @kernel.repr_exported_opaque(exported)
  // Joining was already done at private declaration time
  let proof = OpaqueValue(pf, false)
  guard !opq_state.val.contains(i) else {
    abort("Opaques.declare_private_opaque: handle already declared")
  }
  opq_state.val = opq_state.val.insert(i, proof)
}

///|
pub fn get_current_opaque(
  i : @kernel.OpaqueHandle,
) -> ((@kernel.Constr, @kernel.DelayedUniverses), Bool)? raise {
  match opq_state.val.get(i) {
    None => None
    Some(OpaqueValue(p, b)) => Some((p, b))
    Some(OpaqueCertif(cert)) => {
      let c = cert.force() catch {
        e if @lib.Loc::strip(e) is @library.NotFound => return None
        e => raise e
      }
      Some(opq_proof_of_certificate(c))
    }
  }
}

///|
/// Compute the proof [i] of the current library if it is pending, so that
/// its body can be read in the kernel's record (see [write_opaque]).
/// Nothing if [NotFound] is raised (see the header).
fn opq_compute_current(i : @kernel.OpaqueHandle) -> Unit raise {
  if opq_state.val.get(i) is Some(OpaqueCertif(cert)) {
    let c = cert.force() catch {
      e if @lib.Loc::strip(e) is @library.NotFound => return
      e => raise e
    }
    @kernel.write_opaque(c, @library.Global::safe_env())
  }
}

///|
pub fn get_current_constraints(
  i : @kernel.OpaqueHandle,
) -> @kernel.ContextSet? raise {
  match opq_state.val.get(i) {
    None => None
    Some(OpaqueValue(_, _)) => None
    Some(OpaqueCertif(cert)) => {
      let c = cert.force() catch {
        e if @lib.Loc::strip(e) is @library.NotFound => return None
        e => raise e
      }
      let (_, ctx, _) = @kernel.repr_certificate(c)
      let ctx = match ctx {
        PrivateMonomorphic(ctx) => ctx
        PrivatePolymorphic(_) => @kernel.empty_context_set
      }
      Some(ctx)
    }
  }
}

///|
pub fn dump(
  except~ : @sorted_set.SortedSet[FutureUUID] = @sorted_set.SortedSet::empty(),
) -> (OpaqueDisk, @sorted_map.SortedMap[FutureUUID, @kernel.OpaqueHandle]) raise @lib.Anomaly {
  let cur = opq_state.val
  let n = if cur.is_empty() {
    0
  } else {
    match cur.rev_keys().head() {
      Some(h) => h + 1
      None => 0
    }
  }
  let opaque_table : Array[((@kernel.Constr, @kernel.DelayedUniverses), Bool)?] = Array::make(
    n,
    None,
  )
  let mut f2t_map : @sorted_map.SortedMap[FutureUUID, @kernel.OpaqueHandle] = @sorted_map.SortedMap::empty()
  for h, cu in cur {
    match cu {
      OpaqueValue(p, b) => opaque_table[h] = Some((p, b))
      OpaqueCertif(cert) => {
        let i = h
        let uid = cert.uuid()
        f2t_map = f2t_map.insert(uid, h)
        let c = cert.peek_val()
        if c is None && !except.contains(uid) {
          @lib.anomaly(
            @lib.str("Proof object ") +
            @lib.int(i) +
            @lib.str(" is not checked nor to be checked"),
          )
        }
        opaque_table[i] = match c {
          None => None
          Some(c) => Some(opq_proof_of_certificate(c))
        }
      }
    }
  }
  ({ table: opaque_table, }, f2t_map)
}
