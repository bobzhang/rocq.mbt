// Port of plugins/extraction/json.ml (+ json.mli): production of JSON
// output.
//
// Deviations:
// - Every top-level item is prefixed with [json_] (naming convention of
//   the package, see miniml.mbt; upstream's own [json_*] functions keep
//   their names), except [json_descr]: [preamble] is [json_preamble],
//   [pp_decl] is [json_pp_decl], ...
// - The printers raise (the errors of [Common.pp_global]); [assert false]
//   and the partial [List.hd] / [List.nth] (on a negative index) abort.
// - Evaluation order. OCaml evaluates the elements of a list literal (the
//   entries of [json_dict [...]]) and the operands of [++] right to left:
//   where several of them have effects (the renaming tables and the
//   visible environment updated by [Common.pp_global], warnings, errors),
//   the last ones are computed first.
// - [Pstring.to_string] gives the bytes of the primitive string; they are
//   decoded as UTF-8 (invalid sequences replaced) to build the MoonBit
//   string quoted by [qs].
// - The list/array combinators of [Pp] are the error-polymorphic [bk_*]
//   of pp_raise.mbt.

///|
/// [json_str s]
fn json_str(s : String) -> @lib.Pp {
  @lib.qs(s)
}

///|
/// [json_int i]
fn json_int(i : Int) -> @lib.Pp {
  @lib.int(i)
}

///|
/// [json_bool b]
fn json_bool(b : Bool) -> @lib.Pp {
  if b {
    @lib.str("true")
  } else {
    @lib.str("false")
  }
}

///|
/// [json_global table typ ref]
fn json_global(table : State, typ : Kind, ref_ : Global) -> @lib.Pp raise {
  if is_custom(ref_) {
    json_str(find_custom(ref_))
  } else {
    json_str(pp_global(table, typ, ref_))
  }
}

///|
/// [json_id id]
fn json_id(id : String) -> @lib.Pp {
  json_str(id)
}

///|
/// [json_dict_one (k, v)]
fn json_dict_one(kv : (String, @lib.Pp)) -> @lib.Pp {
  let (k, v) = kv
  json_str(k) + @lib.str(": ") + v
}

///|
/// [json_dict_open l]
fn json_dict_open(l : @list.List[(String, @lib.Pp)]) -> @lib.Pp {
  @lib.str("{") +
  fnl() +
  @lib.str("  ") +
  @lib.hov(0, @lib.prlist_with_sep(@lib.pr_comma, json_dict_one, l))
}

///|
/// [json_dict l]
fn json_dict(l : @list.List[(String, @lib.Pp)]) -> @lib.Pp {
  json_dict_open(l) + fnl() + @lib.str("}")
}

///|
/// [json_list l]
fn json_list(l : @list.List[@lib.Pp]) -> @lib.Pp {
  @lib.str("[") +
  fnl() +
  @lib.str("  ") +
  @lib.hov(0, @lib.prlist_with_sep(@lib.pr_comma, x => x, l)) +
  fnl() +
  @lib.str("]")
}

///|
/// [json_listarr a]
fn json_listarr(a : Array[@lib.Pp]) -> @lib.Pp {
  @lib.str("[") +
  fnl() +
  @lib.str("  ") +
  @lib.hov(0, @lib.prvect_with_sep(@lib.pr_comma, x => x, a)) +
  fnl() +
  @lib.str("]")
}

///|
/// [preamble table mod_name comment used_modules usf]
fn json_preamble(
  table : State,
  mod_name : String,
  comment : @lib.Pp?,
  used_modules : @sorted_set.SortedSet[@kernel.DirPath],
  usf : UnsafeNeeds,
) -> @lib.Pp {
  (match comment {
    None => @lib.mt()
    Some(s) => @lib.str("/* ") + @lib.hov(0, s) + @lib.str(" */") + fnl()
  }) +
  json_dict_open(
    @list.List([
      ("what", json_str("module")),
      ("name", json_id(mod_name)),
      ("need_magic", json_bool(usf.magic)),
      ("need_dummy", json_bool(usf.mldummy)),
      (
        "used_modules",
        json_list(
          @list.List(used_modules.to_array()).map(mf => json_str(
            file_of_modfile(table.get_table(), mf),
          )),
        ),
      ),
    ]),
  )
}

// Pretty-printing of types.

///|
/// [List.nth l (pred i)] ([None] for [Failure _]).
fn[A] json_list_nth_opt(l : @list.List[A], i : Int) -> A? {
  if i < 0 {
    abort("List.nth: invalid argument")
  }
  l.nth(i)
}

///|
/// [json_type table vl t]
fn json_type(table : State, vl : @list.List[String], t : MlType) -> @lib.Pp raise {
  match t {
    Tmeta(_) | TvarPrime(_) => abort("Json.json_type: assert false")
    Tvar(i) =>
      match json_list_nth_opt(vl, i - 1) {
        Some(varid) =>
          json_dict(
            @list.List([
              ("what", json_str("type:var")),
              ("name", json_id(varid)),
            ]),
          )
        None =>
          json_dict(
            @list.List([
              ("what", json_str("type:varidx")),
              ("name", json_int(i)),
            ]),
          )
      }
    Tglob(r, l) => {
      // OCaml evaluates the elements of a list literal right to left
      let args = json_list(l.map(t => json_type(table, vl, t)))
      let name = json_global(table, Type, r)
      json_dict(
        @list.List([
          ("what", json_str("type:glob")),
          ("name", name),
          ("args", args),
        ]),
      )
    }
    Tarr(t1, t2) => {
      let right = json_type(table, vl, t2)
      let left = json_type(table, vl, t1)
      json_dict(
        @list.List([
          ("what", json_str("type:arrow")),
          ("left", left),
          ("right", right),
        ]),
      )
    }
    Tdummy(_) => json_dict(@list.List([("what", json_str("type:dummy"))]))
    Tunknown => json_dict(@list.List([("what", json_str("type:unknown"))]))
    Taxiom => json_dict(@list.List([("what", json_str("type:axiom"))]))
  }
}

// Pretty-printing of expressions.

///|
/// [List.hd]
fn[A] json_list_hd(l : @list.List[A]) -> A {
  match l {
    More(x, ..) => x
    Empty => abort("List.hd: empty list")
  }
}

///|
/// [json_expr table env t]
fn json_expr(table : State, env : Env, t : MlAst) -> @lib.Pp raise {
  // OCaml evaluates the elements of a list literal right to left: the
  // effectful entries are computed from the last one
  match t {
    MLrel(n) =>
      json_dict(
        @list.List([
          ("what", json_str("expr:rel")),
          ("name", json_id(get_db_name(n, env))),
        ]),
      )
    MLapp(f, args) => {
      let pargs = json_list(args.map(a => json_expr(table, env, a)))
      let func = json_expr(table, env, f)
      json_dict(
        @list.List([
          ("what", json_str("expr:apply")),
          ("func", func),
          ("args", pargs),
        ]),
      )
    }
    MLlam(_) as a => {
      let (fl, a_) = collect_lams(a)
      let (fl, env_) = push_vars(fl.map(id_of_mlid), env)
      let body = json_expr(table, env_, a_)
      json_dict(
        @list.List([
          ("what", json_str("expr:lambda")),
          ("argnames", json_list(fl.rev().map(json_id))),
          ("body", body),
        ]),
      )
    }
    MLletin(id, a1, a2) => {
      let (i, env_) = push_vars(@list.List([id_of_mlid(id)]), env)
      let body = json_expr(table, env_, a2)
      let nameval = json_expr(table, env, a1)
      json_dict(
        @list.List([
          ("what", json_str("expr:let")),
          ("name", json_id(json_list_hd(i))),
          ("nameval", nameval),
          ("body", body),
        ]),
      )
    }
    MLglob(r) =>
      json_dict(
        @list.List([
          ("what", json_str("expr:global")),
          ("name", json_global(table, Term, r)),
        ]),
      )
    MLcons(_, r, a) => {
      let pargs = json_list(a.map(x => json_expr(table, env, x)))
      let name = json_global(table, Cons, r)
      json_dict(
        @list.List([
          ("what", json_str("expr:constructor")),
          ("name", name),
          ("args", pargs),
        ]),
      )
    }
    MLtuple(l) =>
      json_dict(
        @list.List([
          ("what", json_str("expr:tuple")),
          ("items", json_list(l.map(x => json_expr(table, env, x)))),
        ]),
      )
    MLcase(_, t, pv) => {
      let cases = json_listarr(pv.map(x => json_one_pat(table, env, x)))
      let expr = json_expr(table, env, t)
      json_dict(
        @list.List([
          ("what", json_str("expr:case")),
          ("expr", expr),
          ("cases", cases),
        ]),
      )
    }
    MLfix(i, ids, defs) => {
      let (ids_, env_) = push_vars(@list.List(ids).rev(), env)
      let ids_ = ids_.rev().to_array()
      let funcs = json_listarr(
        ids_
        .mapi((k, fi) => (fi, defs[k]))
        .map(fiti => {
          let (fi, ti) = fiti
          let body = json_function(table, env_, ti)
          json_dict(
            @list.List([
              ("what", json_str("fix:item")),
              ("name", json_id(fi)),
              ("body", body),
            ]),
          )
        }),
      )
      json_dict(
        @list.List([
          ("what", json_str("expr:fix")),
          ("funcs", funcs),
          ("for", json_int(i)),
        ]),
      )
    }
    MLexn(s) =>
      json_dict(
        @list.List([("what", json_str("expr:exception")), ("msg", json_str(s))]),
      )
    MLdummy(_) => json_dict(@list.List([("what", json_str("expr:dummy"))]))
    MLmagic(a) =>
      json_dict(
        @list.List([
          ("what", json_str("expr:coerce")),
          ("value", json_expr(table, env, a)),
        ]),
      )
    MLaxiom(_) => json_dict(@list.List([("what", json_str("expr:axiom"))]))
    MLuint(i) =>
      json_dict(
        @list.List([
          ("what", json_str("expr:int")),
          ("int", json_str(@kernel.uint63_to_string(i))),
        ]),
      )
    MLfloat(f) =>
      json_dict(
        @list.List([
          ("what", json_str("expr:float")),
          ("float", json_str(@kernel.float64_to_string(f))),
        ]),
      )
    MLstring(s) =>
      json_dict(
        @list.List([
          ("what", json_str("expr:string")),
          (
            "string",
            json_str(@utf8.decode_lossy(@kernel.pstring_to_string(s))),
          ),
        ]),
      )
    MLparray(t, def) => {
      let default = json_expr(table, env, def)
      let elems = json_listarr(t.map(x => json_expr(table, env, x)))
      json_dict(
        @list.List([
          ("what", json_str("expr:array")),
          ("elems", elems),
          ("default", default),
        ]),
      )
    }
  }
}

///|
/// [json_one_pat table env (ids,p,t)]
fn json_one_pat(table : State, env : Env, br : MlBranch) -> @lib.Pp raise {
  let (ids, p, t) = br
  let (ids_, env_) = push_vars(ids.rev_map(id_of_mlid), env)
  // OCaml evaluates the elements of a list literal right to left
  let body = json_expr(table, env_, t)
  let pat = json_gen_pat(table, ids_.rev(), env_, p)
  json_dict(
    @list.List([("what", json_str("case")), ("pat", pat), ("body", body)]),
  )
}

///|
/// [json_gen_pat table ids env p]
fn json_gen_pat(
  table : State,
  ids : @list.List[String],
  env : Env,
  p : MlPattern,
) -> @lib.Pp raise {
  match p {
    Pcons(r, l) =>
      json_cons_pat(table, r, l.map(p => json_gen_pat(table, ids, env, p)))
    Pusual(r) => json_cons_pat(table, r, ids.map(json_id))
    Ptuple(l) =>
      json_dict(
        @list.List([
          ("what", json_str("pat:tuple")),
          ("items", json_list(l.map(p => json_gen_pat(table, ids, env, p)))),
        ]),
      )
    Pwild => json_dict(@list.List([("what", json_str("pat:wild"))]))
    Prel(n) =>
      json_dict(
        @list.List([
          ("what", json_str("pat:rel")),
          ("name", json_id(get_db_name(n, env))),
        ]),
      )
  }
}

///|
/// [json_cons_pat table r ppl]
fn json_cons_pat(
  table : State,
  r : Global,
  ppl : @list.List[@lib.Pp],
) -> @lib.Pp raise {
  json_dict(
    @list.List([
      ("what", json_str("pat:constructor")),
      ("name", json_global(table, Cons, r)),
      ("argnames", json_list(ppl)),
    ]),
  )
}

///|
/// [json_function table env t]
fn json_function(table : State, env : Env, t : MlAst) -> @lib.Pp raise {
  let (bl, t_) = collect_lams(t)
  let (bl, env_) = push_vars(bl.map(id_of_mlid), env)
  let body = json_expr(table, env_, t_)
  json_dict(
    @list.List([
      ("what", json_str("expr:lambda")),
      ("argnames", json_list(bl.rev().map(json_id))),
      ("body", body),
    ]),
  )
}

// Pretty-printing of inductive types declaration.

///|
/// [json_ind table ip pl cv]
fn json_ind(
  table : State,
  ip : MlIndPacket,
  pl : @list.List[String],
  cv : Array[@list.List[MlType]],
) -> @lib.Pp raise {
  // OCaml evaluates the elements of a list literal right to left
  let constructors = json_listarr(
    cv.mapi((idx, c) => {
      let argtypes = json_list(c.map(t => json_type(table, pl, t)))
      let name = json_global(table, Cons, ip.ip_consnames_ref[idx])
      json_dict(@list.List([("name", name), ("argtypes", argtypes)]))
    }),
  )
  let argnames = json_list(pl.map(json_id))
  let name = json_global(table, Type, ip.ip_typename_ref)
  json_dict(
    @list.List([
      ("what", json_str("decl:ind")),
      ("name", name),
      ("argnames", argnames),
      ("constructors", constructors),
    ]),
  )
}

// Pretty-printing of a declaration.

///|
/// [pp_decl table d]
fn json_pp_decl(table : State, d : MlDecl) -> @lib.Pp raise {
  // OCaml evaluates the elements of a list literal right to left
  match d {
    Dind(defs) =>
      bk_prvecti_with_sep(
        @lib.pr_comma,
        (_, p : MlIndPacket) => if p.ip_logical {
          @lib.str("")
        } else {
          json_ind(table, p, p.ip_vars, p.ip_types)
        },
        defs.ind_packets,
      )
    Dtype(r, l, t) => {
      let value = json_type(table, l, t)
      let argnames = json_list(l.map(json_id))
      let name = json_global(table, Type, r)
      json_dict(
        @list.List([
          ("what", json_str("decl:type")),
          ("name", name),
          ("argnames", argnames),
          ("value", value),
        ]),
      )
    }
    Dfix(rv, defs, typs) => {
      let fixlist = json_listarr(
        rv.mapi((i, _) => {
          let value = json_function(table, empty_env(table), defs[i])
          let type_ = json_type(table, @list.List([]), typs[i])
          let name = json_global(table, Term, rv[i])
          json_dict(
            @list.List([
              ("what", json_str("fixgroup:item")),
              ("name", name),
              ("type", type_),
              ("value", value),
            ]),
          )
        }),
      )
      json_dict(
        @list.List([
          ("what", json_str("decl:fixgroup")),
          ("fixlist", fixlist),
        ]),
      )
    }
    Dterm(r, a, t) => {
      let value = json_function(table, empty_env(table), a)
      let type_ = json_type(table, @list.List([]), t)
      let name = json_global(table, Term, r)
      json_dict(
        @list.List([
          ("what", json_str("decl:term")),
          ("name", name),
          ("type", type_),
          ("value", value),
        ]),
      )
    }
  }
}

///|
/// [pp_structure_elem table (l,e)]
fn json_pp_structure_elem(
  table : State,
  e : (String, MlStructureElem),
) -> @list.List[@lib.Pp] raise {
  match e {
    (_, SEdecl(d)) => @list.List([json_pp_decl(table, d)])
    (_, SEmodule(m)) => json_pp_module_expr(table, m.ml_mod_expr)
    (_, SEmodtype(_)) => @list.List([]) // for the moment we simply discard module type
  }
}

///|
/// [pp_module_expr table me]
fn json_pp_module_expr(
  table : State,
  me : MlModuleExpr,
) -> @list.List[@lib.Pp] raise {
  match me {
    MEstruct(_, sel) =>
      sel.map(e => json_pp_structure_elem(table, e)).flatten()
    MEfunctor(_) => @list.List([]) // for the moment we simply discard unapplied functors
    MEident(_) | MEapply(_) => abort("Json.pp_module_expr: assert false") // should be expansed in extract_env
  }
}

///|
/// [pp_struct table mls]
fn json_pp_struct(table : State, mls : MlStructure) -> @lib.Pp raise {
  let pp_sel = (x : (@kernel.ModPath, MlModuleStructure)) => {
    let (mp, sel) = x
    table.with_visibility(mp, @list.List([]), table => {
      let p = @lib.prlist_with_sep(
        @lib.pr_comma,
        x => x,
        sel.map(e => json_pp_structure_elem(table, e)).flatten(),
      )
      p
    })
  }
  // OCaml evaluates the operands of [++] right to left (only one effectful)
  @lib.str(",") +
  fnl() +
  @lib.str("  ") +
  @lib.qs("declarations") +
  @lib.str(": [") +
  fnl() +
  @lib.str("    ") +
  @lib.hov(0, bk_prlist_with_sep(@lib.pr_comma, pp_sel, mls)) +
  fnl() +
  @lib.str("  ]") +
  fnl() +
  @lib.str("}") +
  fnl()
}

///|
/// [file_naming state mp]
fn json_file_naming(state : State, mp : @kernel.DirPath) -> String {
  file_of_modfile(state.get_table(), mp)
}

///|
/// [json_descr]
pub let json_descr : LanguageDescr[State] = {
  keywords: @sorted_set.SortedSet::empty(),
  file_suffix: ".json",
  file_naming: (s, mp) => json_file_naming(s, mp),
  preamble: (t, n, c, u, usf) => json_preamble(t, n, c, u, usf),
  pp_struct: (t, s) => json_pp_struct(t, s),
  sig_suffix: None,
  sig_preamble: (_, _, _, _, _) => @lib.mt(),
  pp_sig: (_, _) => @lib.mt(),
  pp_decl: (t, d) => json_pp_decl(t, d),
  unquote: s => s,
  upper_types: false,
  char_type: None,
  string_type: None,
  modular: true,
  id_of_filename: _ => "Main",
}
