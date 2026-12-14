// Port of interp/reserve.ml: reserved names (types attached to variable
// names by "Implicit Types").
//
// Deviations:
// * The private [key] type is [RsvKey]; [KeyMap] is a sorted map on it and
//   [Environ.QGlobRef.canonize] is the identity (kernel names have no
//   canonical part), so the environment arguments are only kept for API
//   fidelity. [GlobRef.UserOrd.compare] is the structural comparison.
// * The [ReservedSet] module is a private list with [rsv_set_add] /
//   [rsv_set_find] ([find] returns an [Option] instead of raising
//   [Not_found]).
// * [find_reserved_type] returns [None] for OCaml's [Not_found].
// * [revert_reserved_type] is registered with
//   [@engine.set_reserved_typed_name] at initialisation, as the OCaml
//   toplevel [let () = ...]. It catches [Not_found] / [Failure _] (the
//   [Failure] of [List.chop] etc. inside the matcher is the private
//   [NopsFailure]) as OCaml does; any other error escaping the matcher or
//   [detype] (an uncaught exception in OCaml) is an [abort], since the
//   hook is non-raising (kept: non-raising closure type).
// * The summaries are declared at initialisation (top-level [let]s).

///|
#derive(Eq)
priv enum RsvKey {
  RefKey(@kernel.GlobRef)
  Oth
}

///|
impl Compare for RsvKey with compare(k1, k2) {
  match (k1, k2) {
    // [GlobRef.UserOrd.compare], not the HMap key order
    (RefKey(gr1), RefKey(gr2)) => @kernel.GlobRef::raw_compare(gr1, gr2)
    (RefKey(_), Oth) => -1
    (Oth, RefKey(_)) => 1
    (Oth, Oth) => 0
  }
}

///|
fn rsv_canonize_key(_env : @kernel.Env, k : RsvKey) -> RsvKey {
  k
}

///|
fn rsv_mk_ref_key(_env : @kernel.Env, gr : @kernel.GlobRef) -> RsvKey {
  RefKey(gr)
}

///|
fn rsv_set_mem(
  id : String,
  c : NotationConstr,
  l : @list.List[(String, NotationConstr)],
) -> Bool {
  l.any(p => physical_equal(c, p.1) && id == p.0)
}

///|
fn rsv_set_add(
  p : (String, NotationConstr),
  l : @list.List[(String, NotationConstr)],
) -> @list.List[(String, NotationConstr)] {
  if rsv_set_mem(p.0, p.1, l) {
    l
  } else {
    l.prepend(p)
  }
}

///|
fn rsv_set_find(
  f : (String, NotationConstr) -> Bool raise,
  l : @list.List[(String, NotationConstr)],
) -> (String, NotationConstr)? raise {
  for p in l {
    if f(p.0, p.1) {
      return Some(p)
    }
  }
  None
}

///|
fn rsv_keymap_add(
  env : @kernel.Env,
  key : RsvKey,
  data : (String, NotationConstr),
  map : @sorted_map.SortedMap[RsvKey, @list.List[(String, NotationConstr)]],
) -> @sorted_map.SortedMap[RsvKey, @list.List[(String, NotationConstr)]] {
  let key = rsv_canonize_key(env, key)
  let old = match map.get(key) {
    Some(s) => s
    None => @list.List([])
  }
  map.insert(key, rsv_set_add(data, old))
}

///|
let rsv_reserve_table : Ref[@sorted_map.SortedMap[String, NotationConstr]] = @library.Summary::ref_(
  name="reserved-type",
  @sorted_map.SortedMap::empty(),
)

///|
let rsv_reserve_revtable : Ref[
  @sorted_map.SortedMap[RsvKey, @list.List[(String, NotationConstr)]],
] = @library.Summary::ref_(
  name="reserved-type-rev",
  @sorted_map.SortedMap::empty(),
)

///|
/// Rem: NApp(NRef ref,[]) stands for @ref
fn rsv_notation_constr_key(
  env : @kernel.Env,
  c : NotationConstr,
) -> (RsvKey, Int?) {
  match c {
    NApp(NRef(ref_, _), args) => (rsv_mk_ref_key(env, ref_), Some(args.length()))
    NList(_, _, NApp(NRef(ref_, _), args), _, _)
    | NBinderList(_, _, NApp(NRef(ref_, _), args), _, _) =>
      (rsv_mk_ref_key(env, ref_), Some(args.length()))
    NRef(ref_, _) => (rsv_mk_ref_key(env, ref_), None)
    _ => (Oth, None)
  }
}

///|
fn rsv_add_reserved_type(
  env : @kernel.Env,
  p : (String, NotationConstr),
) -> Unit {
  let (id, t) = p
  let key = rsv_notation_constr_key(env, t).0
  rsv_reserve_table.val = rsv_reserve_table.val.insert(id, t)
  rsv_reserve_revtable.val = rsv_keymap_add(
    env,
    key,
    (id, t),
    rsv_reserve_revtable.val,
  )
}

///|
fn rsv_declare_reserved_type_binding(
  env : @kernel.Env,
  lid : @lib.CAst[String],
  t : NotationConstr,
) -> Unit raise @lib.UserError {
  let loc = lid.loc
  let id = lid.v
  if id != @engine.root_of_id(id) {
    @lib.user_err(
      @lib.str(id) +
      @lib.str(
        " is not reservable: it must have no trailing digits, quote, or _.",
      ),
      loc?,
    )
  }
  if rsv_reserve_table.val.contains(id) {
    @lib.user_err(@lib.str(id) + @lib.str(" is already bound to a type."), loc?)
  }
  rsv_add_reserved_type(env, (id, t))
}

///|
/// [declare_reserved_type idl t]
pub fn declare_reserved_type(
  idl : @list.List[@lib.CAst[String]],
  t : NotationConstr,
) -> Unit raise @lib.UserError {
  let env = @library.Global::env()
  idl.rev().each(id => rsv_declare_reserved_type_binding(env, id, t))
}

///|
/// [find_reserved_type id]: [None] stands for OCaml's [Not_found].
pub fn find_reserved_type(id : String) -> NotationConstr? {
  rsv_reserve_table.val.get(@engine.root_of_id(id))
}

///|
fn rsv_constr_key(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  c : @kernel.Constr,
) -> RsvKey {
  let hd = @engine.decompose_app_e(evd, c).0
  let (gr, _) = @engine.dest_ref(evd, hd) catch { @engine.DestKO => return Oth }
  rsv_mk_ref_key(env, gr)
}

///|
/// No [~avoid] argument (fixes the generator type parameter of [detype]).
let rsv_no_avoid : (@engine.Generator[@engine.Fresh], @engine.Fresh)? = None

///|
fn rsv_revert_reserved_type(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Name {
  match rsv_reserve_revtable.val.get(rsv_constr_key(env, evd, t)) {
    None => Anonymous
    Some(reserved) => {
      let t = @pretyping.detype(
        Now,
        flags=@pretyping.DetypeFlags::current(),
        avoid?=rsv_no_avoid,
        env,
        evd,
        t,
      ) catch {
        @library.NotFound | Failure(_) => return Anonymous
        // kept: non-raising closure type (the [Namegen] hook cannot raise)
        e =>
          abort(
            "Reserve.revert_reserved_type: " +
            @lib.string_of_ppcmds(@lib.CErrors::print(e)),
          )
      }
      let factorize_eqns = @pretyping.FactorizeEqnsFlags::current()
      // pedrot: if [Notation_ops.match_notation_constr] may raise
      // [Failure _] then I've introduced a bug...
      let filter : (String, NotationConstr) -> Bool raise = (_, pat) => try {
        ignore(
          match_notation_constr(
            print_parentheses=true,
            factorize_eqns~,
            t,
            vars=@sorted_set.SortedSet::empty(),
            (@list.List([]), pat),
          ),
        )
        true
      } catch {
        NoMatch => false
        e => raise e
      }
      let found = rsv_set_find(filter, reserved) catch {
        NopsFailure(_) | Failure(_) | @library.NotFound => None
        e =>
          abort(
            "Reserve.revert_reserved_type: " +
            @lib.string_of_ppcmds(@lib.CErrors::print(e)),
          )
      }
      match found {
        Some((id, _)) => Name(id)
        None => Anonymous
      }
    }
  }
}

///|
fn init {
  @engine.set_reserved_typed_name(rsv_revert_reserved_type)
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(rsv_reserve_table)
}
