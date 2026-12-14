// Port of tactics/hints.ml (part 2: the hint databases, module [Hint_db]).
// See the header of hints.mbt for the deviations.

///|
/// [Hint_db.t]
pub struct HintDb {
  priv hintdb_state : @kernel.TransparentState
  priv hintdb_cut : HintsPath
  priv hintdb_unfolds : (
    @sorted_set.SortedSet[String],
    @sorted_set.SortedSet[@kernel.Constant],
    @sorted_set.SortedSet[@kernel.ProjRepr],
  )
  priv hintdb_max_id : Int
  priv use_dn_ : Bool
  priv hintdb_map : @sorted_map.SortedMap[@kernel.GlobRef, HintsSearchEntry]
  /// A list of unindexed entries with no associated pattern.
  priv hintdb_nopat : @sorted_set.SortedSet[HintsUid]
  priv hintdb_name : String?
  /// insertion index, hint with uid = key
  priv hintdb_data : @sorted_map.SortedMap[HintsUid, HintsStoredData]
  priv hintdb_names : @sorted_map.SortedMap[
    @kernel.GlobRef,
    @sorted_set.SortedSet[HintsUid],
  ]
  priv hintdb_cache : BtermdnCache
}

///|
/// [next_hint_id db]
fn HintDb::next_hint_id(db : HintDb) -> (HintDb, Int) {
  let h = db.hintdb_max_id
  ({ ..db, hintdb_max_id: db.hintdb_max_id + 1 }, h)
}

///|
/// [Hint_db.empty ?name st use_dn]
pub fn HintDb::empty(
  name? : String,
  st : @kernel.TransparentState,
  use_dn : Bool,
) -> HintDb {
  {
    hintdb_state: st,
    hintdb_cut: PathEmpty,
    hintdb_unfolds: (
      @sorted_set.SortedSet::empty(),
      @sorted_set.SortedSet::empty(),
      @sorted_set.SortedSet::empty(),
    ),
    hintdb_max_id: 0,
    use_dn_: use_dn,
    hintdb_map: @sorted_map.SortedMap::empty(),
    hintdb_nopat: @sorted_set.SortedSet::empty(),
    hintdb_name: name,
    hintdb_data: @sorted_map.SortedMap::empty(),
    hintdb_names: @sorted_map.SortedMap::empty(),
    hintdb_cache: btermdn_empty_cache(),
  }
}

///|
/// [dn_ts db]
fn HintDb::dn_ts(db : HintDb) -> @kernel.TransparentState? {
  if db.use_dn_ {
    Some(db.hintdb_state)
  } else {
    None
  }
}

///|
/// [find0 key db]: we assume here that key is canonical at this point.
fn HintDb::find0(db : HintDb, key : @kernel.GlobRef) -> HintsSearchEntry {
  match db.hintdb_map.get(key) {
    Some(se) => se
    None => hints_empty_se(db.dn_ts())
  }
}

///|
/// [find env key db]
fn HintDb::find(
  db : HintDb,
  _env : @kernel.Env,
  key : @kernel.GlobRef,
) -> HintsSearchEntry {
  let key = key.canonize()
  db.find0(key)
}

///|
/// [realize_tac secvars (id, tac)]
fn hints_realize_tac(
  secvars : @kernel.Pred[String],
  x : HintsStoredData,
) -> FullHint? {
  let (_, tac) = x
  if hints_pred_subset(tac.secvars, secvars) {
    Some(tac)
  } else {
    // Warn about no longer typable hint?
    None
  }
}

///|
/// [has_no_head_evar sigma c]
fn hints_has_no_head_evar(sigma : @engine.EvarMap, c : @kernel.Constr) -> Bool {
  match @engine.kind(sigma, c) {
    Evar(_, _) => false
    App(c, _) => hints_has_no_head_evar(sigma, c)
    Cast(c, _, _) => hints_has_no_head_evar(sigma, c)
    _ => true
  }
}

///|
/// [matches_mode sigma args mode]
fn hints_matches_mode(
  sigma : @engine.EvarMap,
  args : Array[@kernel.Constr],
  mode : Array[HintMode],
) -> @sorted_set.SortedSet[Int]? {
  if mode.length() == args.length() {
    // Forbid all evars appearing in arguments with [ModeFrozen],
    // unconditionally, even when they appear in other arguments.
    let mut forbid : @sorted_set.SortedSet[Int] = @sorted_set.SortedSet::empty()
    for i in 0..<mode.length() {
      let arg = args[i]
      match mode[i] {
        ModeNoHeadEvar if !hints_has_no_head_evar(sigma, arg) => return None
        ModeInput if @engine.occur_existential(sigma, arg) => return None
        ModeFrozen => forbid = forbid.union(@engine.evars_of_term(sigma, arg))
        ModeNoHeadEvar | ModeInput | ModeOutput => ()
      }
    }
    Some(forbid)
  } else {
    None
  }
}

///|
/// [matches_modes sigma args modes]: modes are alternatives. Keep their
/// restrictions separate: merging the sets of allowed evars could permit an
/// application that satisfies none of the declared modes.
fn hints_matches_modes(
  sigma : @engine.EvarMap,
  args : Array[@kernel.Constr],
  modes : @list.List[Array[HintMode]],
) -> @list.List[ModeRestriction] {
  // [forbids] in reverse discovery order, as OCaml's accumulator
  let mut forbids : @list.List[@sorted_set.SortedSet[Int]] = @list.List([])
  for mode in modes {
    match hints_matches_mode(sigma, args, mode) {
      None => ()
      Some(forbid) =>
        if !forbids.any(f => f == forbid) {
          forbids = forbids.prepend(forbid)
        }
    }
  }
  fn to_restriction(forbid : @sorted_set.SortedSet[Int]) -> ModeRestriction {
    let allowed = if forbid.is_empty() {
      @pretyping.AllowedEvars::all()
    } else {
      @pretyping.AllowedEvars::except(forbid)
    }
    { mode_match: allowed, mode_frozen_evars: forbid }
  }

  forbids.rev_map(to_restriction)
}

///|
/// [nopat] hints of the database, as OCaml's
/// [UID.Set.fold (fun uid accu -> UID.Map.get uid data :: accu) nopat []].
fn HintDb::nopat_entries(db : HintDb) -> @list.List[HintsStoredData] {
  db.hintdb_nopat.fold(init=@list.List([]), (accu, uid) => accu.prepend(
    hints_data_get(db.hintdb_data, uid),
  ))
}

///|
/// [merge_entry secvars db nopat pat]
fn HintDb::merge_entry(
  db : HintDb,
  secvars : @kernel.Pred[String],
  nopat : @list.List[HintsStoredData],
  pat : @list.List[HintsStoredData],
) -> @list.List[FullHint] {
  let h = hints_stable_sort(hints_pri_order_int, db.nopat_entries())
  let h = hints_list_merge(hints_pri_order_int, h, nopat)
  let h = hints_list_merge(hints_pri_order_int, h, pat)
  h.filter_map(x => hints_realize_tac(secvars, x))
}

///|
/// [Hint_db.map_none ~secvars db]: all hints which have no pattern.
/// [secvars] represent the set of section variables that can be used in the
/// hint.
pub fn HintDb::map_none(
  db : HintDb,
  secvars~ : @kernel.Pred[String],
) -> @list.List[FullHint] {
  db.merge_entry(secvars, @list.List([]), @list.List([]))
}

///|
/// [Hint_db.map_all env ~secvars k db]: all hints associated to the
/// reference.
pub fn HintDb::map_all(
  db : HintDb,
  env : @kernel.Env,
  secvars~ : @kernel.Pred[String],
  k : @kernel.GlobRef,
) -> @list.List[FullHint] {
  let se = db.find(env, k)
  let data = db.hintdb_data
  let h = hints_stable_sort(hints_pri_order_int, db.nopat_entries())
  let h = hints_merge_set(data, se.sentry_nopat.data, h)
  let h = hints_merge_set(data, se.sentry_pat.data, h)
  h.filter_map(x => hints_realize_tac(secvars, x))
}

///|
/// [Hint_db.map_auto env sigma ~secvars (k, args) concl db]: all hints
/// associated to the reference. Precondition: no evars should appear in the
/// arguments, so no modes are checked.
pub fn HintDb::map_auto(
  db : HintDb,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  secvars~ : @kernel.Pred[String],
  hdc : (@kernel.GlobRef, Array[@kernel.Constr]),
  concl : @kernel.Constr,
) -> @list.List[FullHint] raise {
  let se = db.find(env, hdc.0)
  let pat = hints_lookup_tacs(None, env, sigma, concl, db.hintdb_data, se)
  db.merge_entry(secvars, @list.List([]), pat)
}

///|
/// [Hint_db.map_eauto_modes ?approximate env sigma ~secvars (k, args) concl
/// db]: as [map_eauto], but returns the nonempty list of distinct matching
/// mode restrictions in lookup order, including the evars frozen by each
/// restriction. The entire result is [None] when modes are declared but no
/// mode matches. The first component of the result is [None] if no modes
/// are declared. [approximate] makes the dnet look through transparent
/// constants.
pub fn HintDb::map_eauto_modes(
  db : HintDb,
  approximate? : Bool = false,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  secvars~ : @kernel.Pred[String],
  hdc : (@kernel.GlobRef, Array[@kernel.Constr]),
  concl : @kernel.Constr,
) -> (@clib.NeList[ModeRestriction]?, @list.List[FullHint])? raise {
  let (k, args) = hdc
  let se = db.find(env, k)
  let approximate = if approximate { Some(db.hintdb_cache) } else { None }
  match se.sentry_mode {
    Empty => {
      let pat = hints_lookup_tacs(
        approximate,
        env,
        sigma,
        concl,
        db.hintdb_data,
        se,
      )
      let mode_matches = None
      Some((mode_matches, db.merge_entry(secvars, @list.List([]), pat)))
    }
    modes =>
      match hints_matches_modes(sigma, args, modes) {
        Empty => None
        More(m, tail=ms) => {
          let pat = hints_lookup_tacs(
            approximate,
            env,
            sigma,
            concl,
            db.hintdb_data,
            se,
          )
          let mode_matches = Some(@clib.NeList::of_repr((m, ms)))
          Some((mode_matches, db.merge_entry(secvars, @list.List([]), pat)))
        }
      }
  }
}

///|
/// [Hint_db.map_eauto env sigma ~secvars hdc concl db]: all hints
/// associated to the reference, respecting modes if evars appear in the
/// arguments and using the discrimination net. Returns a [ModeMismatch] if
/// there are declared modes and none matches.
pub fn HintDb::map_eauto(
  db : HintDb,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  secvars~ : @kernel.Pred[String],
  hdc : (@kernel.GlobRef, Array[@kernel.Constr]),
  concl : @kernel.Constr,
) -> WithMode[@list.List[FullHint]] raise {
  match db.map_eauto_modes(env, sigma, secvars~, hdc, concl) {
    Some((mode_matches, hints)) => {
      let mode_match = mode_matches.map(ms => ms.head().mode_match)
      ModeMatch(mode_match, hints)
    }
    None => ModeMismatch
  }
}

///|
/// [is_exact]
fn hints_is_exact(h : HintAst) -> Bool {
  h is Give_exact(_)
}

///|
/// [addkv env gr id v db]: gr must be canonical.
fn HintDb::addkv(
  db : HintDb,
  _env : @kernel.Env,
  gr : @kernel.GlobRef?,
  id : Int,
  v : FullHint,
) -> HintDb {
  let idv = { ..v, db: db.hintdb_name }
  let hintdb_data =
    // XXX this is a hack for backwards compatibility, we should refresh the
    // insertion order to implement a properly scoped Import behaviour
    if db.hintdb_data.contains(v.code.uid) {
      db.hintdb_data
    } else {
      db.hintdb_data.insert(v.code.uid, (id, idv))
    }
  let hintdb_names = match v.name {
    None => db.hintdb_names
    Some(name) => {
      let name = name.canonize()
      let old = match db.hintdb_names.get(name) {
        None => @sorted_set.SortedSet::empty()
        Some(old) => old
      }
      let map = old.insert(v.code.uid)
      db.hintdb_names.insert(name, map)
    }
  }
  match gr {
    None =>
      if !db.hintdb_nopat.contains(v.code.uid) {
        {
          ..db,
          hintdb_nopat: db.hintdb_nopat.insert(v.code.uid),
          hintdb_data,
          hintdb_names,
        }
      } else {
        db
      }
    Some(gr) => {
      let pat = if !db.use_dn_ && hints_is_exact(v.code.obj) {
        None
      } else {
        v.pat
      }
      let oval = db.find0(gr)
      {
        ..db,
        hintdb_map: db.hintdb_map.insert(gr, hints_add_tac(pat, idv, oval)),
        hintdb_data,
        hintdb_names,
      }
    }
  }
}

///|
/// [rebuild_db st' db]
fn HintDb::rebuild_db(db : HintDb, st1 : @kernel.TransparentState) -> HintDb {
  let db1 = {
    ..db,
    hintdb_map: db.hintdb_map.map((_, se) => hints_rebuild_dn(
      Some(st1),
      db.hintdb_data,
      se,
    )),
    hintdb_state: st1,
    hintdb_nopat: @sorted_set.SortedSet::empty(),
    hintdb_cache: btermdn_empty_cache(),
  }
  db.hintdb_nopat.fold(init=db1, (db, id) => if !db.hintdb_nopat.contains(id) {
    { ..db, hintdb_nopat: db.hintdb_nopat.insert(id) }
  } else {
    db
  })
}

///|
/// [add_one env sigma (k, v) db]
fn HintDb::add_one(
  db : HintDb,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  kv : HintsEntryT,
) -> HintDb raise {
  let (k, v) = kv
  let v = hints_instantiate_hint(env, sigma, v)
  let db = match v.code.obj {
    Unfold_nth(egr) => {
      let ts = db.hintdb_state
      let (ids, csts, prjs) = db.hintdb_unfolds
      let (state, unfs) = match egr {
        EvalVarRef(id) =>
          (
            { ..ts, tr_var: ts.tr_var.add(id) },
            (ids.insert(id), csts, prjs),
          )
        EvalConstRef(cst) => {
          // TODO (upstream): do we really want to canonize?
          let cst = cst.canonize()
          (
            { ..ts, tr_cst: ts.tr_cst.add(cst.canonical) },
            (ids, csts.insert(cst), prjs),
          )
        }
        EvalProjectionRef(p) => {
          // TODO (upstream): do we really want to canonize?
          let p = p.canonize()
          (
            { ..ts, tr_prj: ts.tr_prj.add(p) },
            (ids, csts, prjs.insert(p)),
          )
        }
      }
      let db = { ..db, hintdb_unfolds: unfs }
      if db.use_dn_ {
        db.rebuild_db(state)
      } else {
        db
      }
    }
    _ => db
  }
  let (db, id) = db.next_hint_id()
  let k = k.map(gr => gr.canonize())
  db.addkv(env, k, id, v)
}

///|
/// [Hint_db.add_list env sigma l db]
fn HintDb::add_list(
  db : HintDb,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[HintsEntryT],
) -> HintDb raise {
  let mut db = db
  for k in l {
    db = db.add_one(env, sigma, k)
  }
  db
}

///|
/// [remove env st uids data se]
fn hints_remove_se(
  st : @kernel.TransparentState?,
  uids : @sorted_set.SortedSet[HintsUid],
  data : @sorted_map.SortedMap[HintsUid, HintsStoredData],
  se : HintsSearchEntry,
) -> HintsSearchEntry {
  let changed = uids.any(uid => se.sentry_nopat.data.contains(uid) ||
    se.sentry_pat.data.contains(uid))
  if !changed {
    se
  } else {
    let nopat = uids.fold(init=se.sentry_nopat.data, (acc, uid) => acc.remove(
      uid,
    ))
    let pat = uids.fold(init=se.sentry_pat.data, (acc, uid) => acc.remove(uid))
    let se = { ..se, sentry_nopat: { data: nopat }, sentry_pat: { data: pat } }
    hints_rebuild_dn(st, data, se)
  }
}

///|
/// [Hint_db.remove_list env grs db]
pub fn HintDb::remove_list(
  db : HintDb,
  _env : @kernel.Env,
  grs : @list.List[@kernel.GlobRef],
) -> HintDb {
  let mut grset : @sorted_set.SortedSet[@kernel.GlobRef] = @sorted_set.SortedSet::empty()
  let mut uids : @sorted_set.SortedSet[HintsUid] = @sorted_set.SortedSet::empty()
  for gr in grs {
    let gr = gr.canonize()
    match db.hintdb_names.get(gr) {
      None => ()
      Some(uids1) => uids = uids1.union(uids)
    }
    grset = grset.insert(gr)
  }
  let dn_ts = db.dn_ts()
  let hintdb_map = db.hintdb_map.map((_, se) => hints_remove_se(
    dn_ts,
    uids,
    db.hintdb_data,
    se,
  ))
  let hintdb_nopat = db.hintdb_nopat.difference(uids)
  let hintdb_data = uids.fold(init=db.hintdb_data, (accu, uid) => accu.remove(
    uid,
  ))
  let hintdb_names = grset.fold(init=db.hintdb_names, (accu, gr) => accu.remove(
    gr,
  ))
  { ..db, hintdb_map, hintdb_nopat, hintdb_data, hintdb_names }
}

///|
/// [Hint_db.remove_one env gr db]
pub fn HintDb::remove_one(
  db : HintDb,
  env : @kernel.Env,
  gr : @kernel.GlobRef,
) -> HintDb {
  db.remove_list(env, @list.List([gr]))
}

///|
/// [get_entry data se]
fn hints_get_entry(
  data : @sorted_map.SortedMap[HintsUid, HintsStoredData],
  se : HintsSearchEntry,
) -> @list.List[FullHint] {
  let h = hints_merge_set(
    data,
    se.sentry_nopat.data,
    hints_merge_set(data, se.sentry_pat.data, @list.List([])),
  )
  h.map(x => x.1)
}

///|
/// [Hint_db.iter f db]
pub fn HintDb::iter(
  db : HintDb,
  f : (@kernel.GlobRef?, @list.List[Array[HintMode]], @list.List[FullHint]) -> Unit raise?,
) -> Unit raise? {
  let nopat = db.nopat_entries().map(x => x.1)
  f(None, @list.List([]), nopat)
  for k, se in db.hintdb_map {
    f(Some(k), se.sentry_mode, hints_get_entry(db.hintdb_data, se))
  }
}

///|
/// [Hint_db.fold f db accu]
pub fn[A] HintDb::fold(
  db : HintDb,
  f : (@kernel.GlobRef?, @list.List[Array[HintMode]], @list.List[FullHint], A) -> A raise?,
  accu : A,
) -> A raise? {
  let nopat = db.nopat_entries().map(x => x.1)
  let mut accu = f(None, @list.List([]), nopat, accu)
  for k, se in db.hintdb_map {
    accu = f(Some(k), se.sentry_mode, hints_get_entry(db.hintdb_data, se), accu)
  }
  accu
}

///|
/// [Hint_db.transparent_state db]
pub fn HintDb::transparent_state(db : HintDb) -> @kernel.TransparentState {
  db.hintdb_state
}

///|
/// [Hint_db.set_transparent_state db st]
pub fn HintDb::set_transparent_state(
  db : HintDb,
  st : @kernel.TransparentState,
) -> HintDb {
  if db.use_dn_ {
    db.rebuild_db(st)
  } else {
    { ..db, hintdb_state: st, hintdb_cache: btermdn_empty_cache() }
  }
}

///|
/// [Hint_db.add_cut env path db]
pub fn HintDb::add_cut(
  db : HintDb,
  env : @kernel.Env,
  path : HintsPath,
) -> HintDb {
  { ..db, hintdb_cut: normalize_path(env, PathOr(db.hintdb_cut, path)) }
}

///|
/// [Array.equal hint_mode_eq]
fn hints_mode_array_eq(m1 : Array[HintMode], m2 : Array[HintMode]) -> Bool {
  if m1.length() != m2.length() {
    return false
  }
  for i in 0..<m1.length() {
    if !hints_hint_mode_eq(m1[i], m2[i]) {
      return false
    }
  }
  true
}

///|
/// [Hint_db.add_mode env gr m db]
fn HintDb::add_mode(
  db : HintDb,
  env : @kernel.Env,
  gr : @kernel.GlobRef,
  m : Array[HintMode],
) -> HintDb {
  let se = db.find(env, gr)
  // [List.remove (Array.equal hint_mode_eq) m se.sentry_mode]
  let others = se.sentry_mode.filter(m1 => !hints_mode_array_eq(m, m1))
  let se = { ..se, sentry_mode: others.prepend(m) }
  { ..db, hintdb_map: db.hintdb_map.insert(gr, se) }
}

///|
/// [Hint_db.cut db]
pub fn HintDb::cut(db : HintDb) -> HintsPath {
  db.hintdb_cut
}

///|
/// [Hint_db.unfolds db]
pub fn HintDb::unfolds(
  db : HintDb,
) -> (
  @sorted_set.SortedSet[String],
  @sorted_set.SortedSet[@kernel.Constant],
  @sorted_set.SortedSet[@kernel.ProjRepr],
) {
  db.hintdb_unfolds
}

///|
/// [Hint_db.add_modes modes db]
pub fn HintDb::add_modes(db : HintDb, modes : HintModes) -> HintDb {
  let dn_ts = db.dn_ts()
  let mut map = db.hintdb_map
  for gr, m in modes.modes {
    match map.get(gr) {
      None => map = map.insert(gr, { ..hints_empty_se(dn_ts), sentry_mode: m })
      Some(e) => map = map.insert(gr, { ..e, sentry_mode: m.concat(e.sentry_mode) })
    }
  }
  { ..db, hintdb_map: map }
}

///|
/// [Hint_db.modes db]
pub fn HintDb::modes(db : HintDb) -> HintModes {
  { modes: db.hintdb_map.map((_, se) => se.sentry_mode) }
}

///|
/// [Hint_db.find_mode env gr db]
pub fn HintDb::find_mode(
  db : HintDb,
  _env : @kernel.Env,
  gr : @kernel.GlobRef,
) -> @list.List[Array[HintMode]] raise @library.NotFound {
  match db.hintdb_map.get(gr) {
    Some(se) => se.sentry_mode
    None => raise @library.NotFound
  }
}

///|
/// [Hint_db.use_dn db]
pub fn HintDb::use_dn(db : HintDb) -> Bool {
  db.use_dn_
}
