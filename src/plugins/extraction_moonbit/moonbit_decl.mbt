// Not in upstream: declarations, structures, the preamble, the runtime and
// the language description of the MoonBit backend (see PORTING.md,
// "Extraction to MoonBit").

///|
fn mb_ast_exists(
  p : (@extraction.MlAst) -> Bool,
  t : @extraction.MlAst,
) -> Bool {
  if p(t) {
    return true
  }
  match t {
    MLapp(f, a) => mb_ast_exists(p, f) || a.iter().any(x => mb_ast_exists(p, x))
    MLlam(_, b) => mb_ast_exists(p, b)
    MLletin(_, a, b) => mb_ast_exists(p, a) || mb_ast_exists(p, b)
    MLcons(_, _, a) | MLtuple(a) => a.iter().any(x => mb_ast_exists(p, x))
    MLcase(_, e, pv) =>
      mb_ast_exists(p, e) || pv.iter().any(br => mb_ast_exists(p, br.2))
    MLfix(_, _, defs) => defs.iter().any(x => mb_ast_exists(p, x))
    MLmagic(a) => mb_ast_exists(p, a)
    MLparray(t, d) =>
      t.iter().any(x => mb_ast_exists(p, x)) || mb_ast_exists(p, d)
    _ => false
  }
}

///|
fn mb_pat_exists(
  p : (@extraction.Global) -> Bool,
  pat : @extraction.MlPattern,
) -> Bool {
  match pat {
    Pcons(r, l) => p(r) || l.iter().any(x => mb_pat_exists(p, x))
    Pusual(r) => p(r)
    Ptuple(l) => l.iter().any(x => mb_pat_exists(p, x))
    _ => false
  }
}

///|
fn mb_type_exists(
  p : (@extraction.Global) -> Bool,
  t : @extraction.MlType,
) -> Bool {
  match t {
    Tglob(r, l) => p(r) || l.iter().any(x => mb_type_exists(p, x))
    Tarr(a, b) => mb_type_exists(p, a) || mb_type_exists(p, b)
    Tmeta({ contents: Some(u), .. }) => mb_type_exists(p, u)
    _ => false
  }
}

///|
fn mb_ctor_uonly(r : @extraction.Global) -> Bool {
  match mb_ind_of_ctor(r) {
    Some(i) => mb_is_uonly(i)
    None => false
  }
}

///|
/// Must the term [a] of type [t] be printed in the universal
/// representation? (magic, a non-regular inductive, or a reference to a
/// universal constant without typed facade)
fn mb_needs_univ(a : @extraction.MlAst, t : @extraction.MlType) -> Bool {
  mb_type_exists(mb_is_uonly, t) ||
  mb_ast_exists(
    x => {
      match x {
        MLmagic(_) => true
        MLglob(r) =>
          match mb_ginfo.val.get(r) {
            Some(i) => i.univ && !i.facade
            None => false
          }
        MLcons(_, r, _) => mb_ctor_uonly(r)
        MLapp(MLglob(g), args) => mb_threads_univ(g, args)
        MLcase(ty, _, pv) =>
          mb_type_exists(mb_is_uonly, ty) ||
          pv.iter().any(br => mb_pat_exists(mb_ctor_uonly, br.1))
        _ => false
      }
    },
    a,
  )
}

///|
/// (not in upstream) Does the call [g args] pass a variable whose
/// conversion between the typed and the universal representations is
/// proportional to its size (a value of a recursive inductive type) to a
/// universal constant [g] with a typed facade? The caller is then printed
/// in the universal representation too, so that the value, typically the
/// state of a loop (the stack of the extracted Menhir interpreter), is not
/// converted back and forth at each call: "contagion" from callee to
/// caller, decided in the collect pass, which sees the callees first.
fn mb_threads_univ(
  g : @extraction.Global,
  args : @list.List[@extraction.MlAst],
) -> Bool {
  match mb_ginfo.val.get(g) {
    Some(i) if i.univ && i.facade => {
      let args = args.to_array()
      let (ts, _) = mb_decomp(i.typ, args.length())
      args
      .mapi((k, x) => x is MLrel(_) && k < ts.length() && mb_costly_type(ts[k]))
      .iter()
      .any(b => b)
    }
    _ => false
  }
}

///|
/// (not in upstream) The typed constants of the current structure that
/// universal code calls with a variable of a recursive type (see
/// [mb_backward_sel]): printed in the universal representation.
let mb_force_univ : Ref[@sorted_set.SortedSet[@extraction.Global]] = Ref(
  @sorted_set.SortedSet::empty(),
)

///|
/// The constants (Dterm, Dfix) of a structure.
fn mb_defined_sel(
  sel : @extraction.MlModuleStructure,
  acc : Array[(@extraction.Global, @extraction.MlAst)],
) -> Unit {
  for e in sel {
    match e.1 {
      SEdecl(Dterm(r, a, _)) => acc.push((r, a))
      SEdecl(Dfix(rv, defs, _)) =>
        for i, r in rv {
          acc.push((r, defs[i]))
        }
      SEmodule({ ml_mod_expr: MEstruct(_, sel), .. }) =>
        mb_defined_sel(sel, acc)
      _ => ()
    }
  }
}

///|
/// The converse of [mb_threads_univ]: a universal constant of the
/// structure that calls a typed constant [g] of the same structure with a
/// variable of a recursive type, or whose result has a recursive type,
/// or that uses a typed constant [g] (no parameter) of a recursive type,
/// would convert the value at each call (the extracted Menhir
/// interpreter's [step] calling [state_of_stack] on its stack,
/// [reduce_step] calling [prod_rhs_rev]); [g] is added to
/// [mb_force_univ]. Returns whether the set grew (the collect pass is then
/// run again, until a fixed point).
fn mb_backward_sel(
  decls : Array[(@extraction.Global, @extraction.MlAst)],
) -> Bool {
  let defined = @sorted_set.SortedSet(decls.map(d => d.0))
  let mut grew = false
  for d in decls {
    let univ = match mb_ginfo.val.get(d.0) {
      Some(i) => i.univ
      None => false
    }
    if !univ {
      continue
    }
    ignore(
      mb_ast_exists(
        x => {
          if x is MLapp(MLglob(g), args) &&
            defined.contains(g) &&
            !@extraction.is_custom(g) &&
            !mb_force_univ.val.contains(g) &&
            mb_ginfo.val.get(g) is Some(gi) &&
            !gi.univ {
            let args = args.to_array()
            let (ts, rt) = mb_decomp(gi.typ, args.length())
            let costly_result = ts.length() == args.length() &&
              args.length() >= gi.arity &&
              mb_costly_type(rt)
            if costly_result ||
              args
              .mapi((k, a) => {
                a is MLrel(_) && k < ts.length() && mb_costly_type(ts[k])
              })
              .iter()
              .any(b => b) {
              mb_force_univ.val = mb_force_univ.val.insert(g)
              grew = true
            }
          } else if x is MLglob(g) &&
            defined.contains(g) &&
            !@extraction.is_custom(g) &&
            !mb_force_univ.val.contains(g) &&
            mb_ginfo.val.get(g) is Some(gi) &&
            !gi.univ &&
            gi.arity == 0 &&
            mb_costly_type(gi.typ) {
            // a constant of a recursive type, converted at each use
            mb_force_univ.val = mb_force_univ.val.insert(g)
            grew = true
          }
          false
        },
        d.1,
      ),
    )
  }
  grew
}

///|
/// Is [t] built on a recursive inductive type (its conversion to the
/// universal representation copies the whole value)?
fn mb_costly_type(t : @extraction.MlType) -> Bool {
  match mb_expand(t) {
    // an array of converted elements
    Tglob(r, More(t, tail=Empty)) if mb_custom_of_type(r) is Some(s) &&
      mb_container_base(s) == "RocqPArray" => !mb_conv_is_id((_, _) => None, t)
    Tglob(r, l) =>
      (match mb_inds.val.get(r) {
        Some(ii) => mb_ind_recursive(ii.ind)
        None => false
      }) ||
      l.iter().any(mb_costly_type)
    Tarr(_, _) => false
    Tmeta({ contents: Some(u), .. }) => mb_costly_type(u)
    _ => false
  }
}

///|
/// Does a constructor of [ind] have an argument of one of its types?
fn mb_ind_recursive(ind : @extraction.MlInd) -> Bool {
  let refs = ind.ind_packets.map(p => p.ip_typename_ref)
  ind.ind_packets
  .iter()
  .any(p => {
    p.ip_types
    .iter()
    .any(l => l.iter().any(t => mb_type_exists(r => refs.contains(r), t)))
  })
}

///|
fn mb_has_exn(a : @extraction.MlAst) -> Bool {
  mb_ast_exists(x => x is (MLexn(_) | MLaxiom(_)), a)
}

///|
/// Is any universal declaration printed in the current file?
let mb_file_has_univ : Ref[Bool] = Ref(false)

///|
/// The information of a constant (see [GInfo]).
fn mb_term_info(
  r : @extraction.Global,
  a : @extraction.MlAst,
  t : @extraction.MlType,
  isfix : Bool,
  univ : Bool,
) -> GInfo {
  if @extraction.is_custom(r) {
    let k = mb_nb_arrows(t)
    // an enumeration is a thunk, as below (moonc's wasm-gc linker crash)
    let thunk = k == 0 && (mb_has_tvar(t) || mb_const_enum_type(t))
    return { arity: k, thunk, univ: false, facade: false, typ: t, }
  }
  let k = mb_min(@extraction.nb_lams(a), mb_nb_arrows(t))
  let thunk = k == 0 &&
    (isfix || mb_has_tvar(t) || mb_has_exn(a) || mb_const_enum_type(t))
  let facade = univ && !mb_has_tvar(t) && !mb_type_exists(mb_is_uonly, t)
  { arity: k, thunk, univ, facade, typ: t, }
}

///|
/// Is the inductive non-regular: one of its packets used, in the types of
/// the constructors, with other arguments than its own parameters?
fn mb_nonregular(ind : @extraction.MlInd) -> Bool {
  let refs = ind.ind_packets.map(p => p.ip_typename_ref)
  ind.ind_packets
  .iter()
  .any(p => {
    let n = p.ip_vars.length()
    p.ip_types
    .iter()
    .any(l => l.iter().any(t => mb_type_exists_args(refs, n, t)))
  })
}

///|
fn mb_type_exists_args(
  refs : Array[@extraction.Global],
  n : Int32,
  t : @extraction.MlType,
) -> Bool {
  match t {
    Tglob(r, l) => {
      let bad = refs.contains(r) &&
        !(l.length() == n &&
        l
        .to_array()
        .mapi((i, x) => x is Tvar(j) && j == i + 1)
        .iter()
        .all(b => b))
      bad || l.iter().any(x => mb_type_exists_args(refs, n, x))
    }
    Tarr(a, b) =>
      mb_type_exists_args(refs, n, a) || mb_type_exists_args(refs, n, b)
    _ => false
  }
}

///|
/// The collect pass of a declaration: the tables of the inductives, the
/// abbreviations and the constants, with the choice of the
/// representation.
fn mb_collect_decl(d : @extraction.MlDecl) -> Unit {
  let univ_all = (moonbit_universal_flag.get)()
  match d {
    Dind(ind) => {
      let uonly = mb_nonregular(ind)
      for i, p in ind.ind_packets {
        mb_add_type_label(p.ip_typename)
        mb_inds.val = mb_inds.val.insert(p.ip_typename_ref, {
          ind,
          packet: i,
          uonly,
        })
        // the core computes [ind_equiv] for OCaml only: the canonical name
        // of the inductive, if it is not its user name. Only for the
        // inductives printed as a MoonBit type with constructors (not a
        // singleton, an inductive represented by RocqObj or a custom one,
        // which are printed as in an extraction without the original).
        if p.ip_typename_ref.glob is IndRef({ mind: kp, .. }) &&
          kp.canonical != kp.user &&
          !(ind.ind_kind is Singleton) &&
          !uonly &&
          !p.ip_logical {
          let mind = @kernel.KerPair::make1(kp.canonical)
          let inst = p.ip_typename_ref.inst
          let canon = (g : @kernel.GlobRef) => {
            ({ glob: g, inst, } : @extraction.Global)
          }
          let orig = canon(@kernel.GlobRef::IndRef({ mind, idx: i, }))
          if !@extraction.is_custom(p.ip_typename_ref) &&
            !@extraction.is_custom(orig) {
            mb_equivs.val = mb_equivs.val.insert(p.ip_typename_ref, orig)
            for j, cr in p.ip_consnames_ref {
              mb_equivs.val = mb_equivs.val.insert(
                cr,
                canon(
                  @kernel.GlobRef::ConstructRef({
                    ind: { mind, idx: i, },
                    idx: j + 1,
                  }),
                ),
              )
            }
          }
        }
        for j, cr in p.ip_consnames_ref {
          mb_ctors.val = mb_ctors.val.insert(cr, (ind, i, j))
        }
        // stale entries of an earlier extraction (e.g. before Set
        // Extraction KeepSingleton) are removed
        mb_aliases.val = mb_aliases.val.remove(p.ip_typename_ref)
        if ind.ind_kind is Singleton && !p.ip_logical && p.ip_types.length() > 0 {
          match p.ip_types[0] {
            More(t, ..) =>
              mb_aliases.val = mb_aliases.val.insert(
                p.ip_typename_ref,
                (p.ip_vars.length(), t),
              )
            Empty => ()
          }
        }
      }
    }
    Dtype(r, vl, t) => {
      if r.glob is ConstRef(cst) {
        mb_add_type_label(cst.user.label)
      }
      if !@extraction.is_custom(r) && !(t is Taxiom) {
        mb_aliases.val = mb_aliases.val.insert(r, (vl.length(), t))
      } else {
        match mb_custom_var(r) {
          Some(a) => mb_aliases.val = mb_aliases.val.insert(r, a)
          None => mb_aliases.val = mb_aliases.val.remove(r)
        }
      }
    }
    Dterm(r, a, t) => {
      let univ = !@extraction.is_custom(r) &&
        (univ_all || mb_force_univ.val.contains(r) || mb_needs_univ(a, t))
      if univ {
        mb_file_has_univ.val = true
      }
      mb_ginfo.val = mb_ginfo.val.insert(r, mb_term_info(r, a, t, false, univ))
    }
    Dfix(rv, defs, typs) => {
      // the group is universal if one of its members is (the members are
      // first registered as typed)
      for i, r in rv {
        mb_ginfo.val = mb_ginfo.val.insert(
          r,
          mb_term_info(r, defs[i], typs[i], true, false),
        )
      }
      let univ = univ_all ||
        rv
        .mapi((i, r) => {
          !@extraction.is_custom(r) &&
          (mb_force_univ.val.contains(r) || mb_needs_univ(defs[i], typs[i]))
        })
        .iter()
        .any(b => b)
      if univ {
        mb_file_has_univ.val = true
      }
      for i, r in rv {
        let u = univ && !@extraction.is_custom(r)
        mb_ginfo.val = mb_ginfo.val.insert(
          r,
          mb_term_info(r, defs[i], typs[i], true, u),
        )
      }
    }
  }
}

///|
fn mb_collect_sel(sel : @extraction.MlModuleStructure) -> Unit {
  for e in sel {
    match e.1 {
      SEdecl(d) => mb_collect_decl(d)
      SEmodule({ ml_mod_expr: MEstruct(_, sel), .. }) => mb_collect_sel(sel)
      _ => ()
    }
  }
}

// Printing of declarations.

///|
fn mb_vc_none(_ : Int32, _ : Bool) -> String? {
  None
}

///|
/// [pub fn[G] name(params) -> R {\n body\n}] or a [let] / a thunk.
fn mb_print_fn(
  c : Ctx,
  name : String,
  info : GInfo,
  params : Array[String],
  ret : String,
  generics : String,
  body : String,
) -> String {
  ignore(c)
  if info.arity == 0 && !info.thunk {
    "pub let " + name + " : " + ret + " = " + body + "\n"
  } else if info.arity == 0 && generics == "" && !mb_is_closed(body) {
    // computed once, at the first use (OCaml: once, at the start). The cell
    // does not refer to the function: MoonBit rejects a [let] that depends
    // on itself, as that of a coinductive constant would.
    mb_memo_fn("pub fn ", name, ret, body)
  } else {
    "pub fn" +
    generics +
    " " +
    name +
    "(" +
    params.join(", ") +
    ") -> " +
    ret +
    " {\n  " +
    body +
    "\n}\n"
  }
}

///|
/// A constant (Dterm, member of a Dfix).
fn mb_pp_term(
  c : Ctx,
  r : @extraction.Global,
  a : @extraction.MlAst,
  t : @extraction.MlType,
) -> String raise {
  if @extraction.is_inline_custom(r) {
    return ""
  }
  let name = mb_global(c, Term, r)
  let info = match mb_ginfo.val.get(r) {
    Some(i) => i
    None => mb_term_info(r, a, t, false, false)
  }
  let k = info.arity
  let (ts, rt) = mb_decomp(t, k)
  let gen = mb_generics(t)
  if @extraction.is_custom(r) {
    let s = @extraction.find_custom(r)
    let xs = Array::makei(k, i => "x__" + (i + 1).to_string())
    let params = xs.mapi((i, x) => x + " : " + mb_type(c, [], ts[i]))
    let body = match mb_infix_op(s) {
      Some(op) if k == 2 => mb_infix(op, xs[0], xs[1])
      _ => mb_call(c, false, mb_paren(s), k, false, xs)
    }
    return "// User defined extraction\n" +
      mb_print_fn(c, name, info, params, mb_type(c, [], rt), gen, body)
  }
  let (bl, body) = @extraction.collect_n_lams(k, a)
  let (names, env) = @extraction.push_vars(
    bl.map(@extraction.id_of_mlid),
    @extraction.empty_env(c.table),
  )
  let names = names.rev().to_array().map(mb_var)
  if !info.univ {
    let params = names.mapi((i, x) => x + " : " + mb_type(c, [], ts[i]))
    let pb = mb_texpr(
      c,
      env,
      (@sorted_map.SortedMap::empty() : LocalAr),
      2,
      body,
      [],
    )
    mb_print_fn(c, name, info, params, mb_type(c, [], rt), gen, pb)
  } else {
    let params = names.map(x => x + " : RocqObj")
    let pb = mb_uexpr(
      c,
      env,
      (@sorted_map.SortedMap::empty() : LocalAr),
      2,
      body,
      [],
    )
    let impl_ = mb_print_fn(c, name + "__u", info, params, "RocqObj", "", pb)
    if !info.facade {
      return impl_
    }
    // the typed facade
    let xs = Array::makei(k, i => "x__" + (i + 1).to_string())
    let params = xs.mapi((i, x) => x + " : " + mb_type(c, [], ts[i]))
    let call = if info.thunk {
      name + "__u()"
    } else if k == 0 {
      name + "__u"
    } else {
      name +
      "__u(" +
      xs.mapi((i, x) => mb_box(c, mb_vc_none, ts[i], x)).join(", ") +
      ")"
    }
    let body = mb_unbox(c, mb_vc_none, rt, call)
    impl_ +
    "\n" +
    mb_print_fn(c, name, info, params, mb_type(c, [], rt), gen, body)
  }
}

///|
/// [Name[A, B]] of a packet.
fn mb_packet_type(
  c : Ctx,
  p : @extraction.MlIndPacket,
  vl : Array[String],
) -> String raise {
  let n = mb_type_name(c, p.ip_typename_ref)
  if vl.is_empty() {
    n
  } else {
    n + "[" + vl.join(", ") + "]"
  }
}

///|
/// A packet of an inductive (typed), and its conversions.
fn mb_pp_packet(
  c : Ctx,
  ind : @extraction.MlInd,
  p : @extraction.MlIndPacket,
  conv : Bool,
) -> String raise {
  let r = p.ip_typename_ref
  if @extraction.is_custom(r) {
    return ""
  }
  if p.ip_logical {
    return "// " +
      p.ip_typename +
      " : logical inductive, with constructors : " +
      p.ip_consnames.join(" ") +
      "\n\n"
  }
  let vl = mb_tvars(p.ip_vars)
  let gen = if vl.is_empty() { "" } else { "[" + vl.join(", ") + "]" }
  // an inductive equal to another one: an alias, whose constructors and
  // conversions are those of the original (see [mb_canon])
  if !(ind.ind_kind is Singleton) && mb_canon(r) != r {
    return "pub type " +
      mb_global(c, Type, r) +
      gen +
      " = " +
      mb_packet_type(c, p, vl) +
      "\n\n"
  }
  let tname = mb_type_name(c, r)
  if ind.ind_kind is Singleton {
    let t = match p.ip_types[0] {
      More(t, ..) => mb_type(c, vl, t)
      Empty => "Unit"
    }
    if p.ip_types[0] is More(t0, ..) && mb_expand(t0) is Tvar(_) {
      return "// singleton inductive " +
        tname +
        ", whose constructor was " +
        p.ip_consnames[0] +
        " (expanded)\n\n"
    }
    return "// singleton inductive, whose constructor was " +
      p.ip_consnames[0] +
      "\npub type " +
      tname +
      gen +
      " = " +
      t +
      "\n\n"
  }
  if mb_is_uonly(r) {
    return "// " +
      tname +
      ": a non-regular inductive type, represented by RocqObj\n\n"
  }
  let buf = StringBuilder()
  let coind = mb_is_coind(c, r)
  let fields = mb_struct_fields(c, r)
  let ctors = p.ip_consnames_ref.map(cr => mb_ctor_name(c, cr))
  match fields {
    Some(fs) => {
      buf.write_string("pub(all) struct " + tname + gen + " {\n")
      let ts = p.ip_types[0].to_array()
      for i, f in fs {
        buf.write_string("  " + f + " : " + mb_type(c, vl, ts[i]) + "\n")
      }
      buf.write_string("}\n")
    }
    None =>
      if p.ip_types.is_empty() {
        buf.write_string("pub(all) enum " + tname + gen + " {}\n")
      } else {
        buf.write_string("pub(all) enum " + tname + gen + " {\n")
        for j, l in p.ip_types {
          let args = l.map(t => mb_type(c, vl, t)).to_array()
          buf.write_string(
            "  " +
            ctors[j] +
            (if args.is_empty() { "" } else { "(" + args.join(", ") + ")" }) +
            "\n",
          )
        }
        buf.write_string("}\n")
      }
  }
  if conv {
    let ty = mb_packet_type(c, p, vl)
    let ty = if coind { "RocqLazy[" + ty + "]" } else { ty }
    let vc = (i : Int32, to : Bool) => {
      Some((if to { "t" } else { "o" }) + i.to_string())
    }
    let cs = []
    for i, v in vl {
      cs.push("t" + (i + 1).to_string() + " : (" + v + ") -> RocqObj")
      cs.push("o" + (i + 1).to_string() + " : (RocqObj) -> " + v)
    }
    let cs_to = cs
    let cs_of = cs
    let arms_to = []
    let arms_of = []
    c.in_conv = true
    for j, l in p.ip_types {
      let l = l.to_array()
      let xs = l.mapi((i, _) => "a" + (i + 1).to_string())
      let pat = match fields {
        Some(fs) => "{ " + fs.mapi((i, f) => f + ": " + xs[i]).join(", ") + " }"
        None =>
          tname +
          "::" +
          ctors[j] +
          (if xs.is_empty() { "" } else { "(" + xs.join(", ") + ")" })
      }
      let boxed = l.mapi((i, t) => mb_box(c, vc, t, xs[i]))
      // (a shared constant: moonc's js backend may declare the constant
      // that it makes of [Con0(j)], in an instance of a generic function,
      // after the code that runs it when the program starts)
      let v = if boxed.is_empty() {
        let (pre, suf) = mb_con_parts(j, 0)
        mb_share(pre, [], suf, "RocqObj")
      } else {
        mb_con(j, boxed)
      }
      arms_to.push(pat + " => " + v)
      let unboxed = l.mapi((i, t) => mb_unbox(c, vc, t, xs[i]))
      let v = match fields {
        Some(fs) =>
          tname +
          "::{ " +
          fs.mapi((i, f) => f + ": " + unboxed[i]).join(", ") +
          " }"
        None =>
          tname +
          "::" +
          ctors[j] +
          (if xs.is_empty() { "" } else { "(" + unboxed.join(", ") + ")" })
      }
      arms_of.push(mb_con(j, xs) + " => " + v)
    }
    c.in_conv = false
    arms_of.push("_ => " + mb_abort("rocq: bad value of " + tname))
    let conv_to = mb_conv_name(c, r, true)
    let conv_of = mb_conv_name(c, r, false)
    let match_to = (x : String) => {
      "match " +
      x +
      " {\n" +
      arms_to.map(a => "    " + a + "\n").join("") +
      "  }"
    }
    let match_of = (x : String) => {
      "match " +
      x +
      " {\n" +
      arms_of.map(a => "    " + a + "\n").join("") +
      "  }"
    }
    let (body_to, body_of) = if coind && vl.is_empty() {
      // (not in upstream) the universal version keeps a way back to the
      // typed value, through the cell of the type: a value converted back
      // and forth (at each step of the extracted Menhir interpreter) does
      // not get a new layer of conversion each time
      let cell = conv_to + "_cell"
      buf.write_string(
        "\nlet " + cell + " : RocqForeignCell[" + ty + "] = { v: None }\n",
      )
      (
        "let u = RocqLazy::make(fn() { " +
        match_to("x.force()") +
        " })\n  u.set_back(fn() { " +
        cell +
        ".v = Some(x) })\n  RocqObj::Lz(u)",
        "match rocq_lazy_of_obj_back(" +
        cell +
        ", o) {\n    Some(x) => x\n    None => RocqLazy::make(fn() { " +
        match_of("rocq_force(o)") +
        " })\n  }",
      )
    } else if coind {
      (
        "RocqObj::Lz(RocqLazy::make(fn() { " + match_to("x.force()") + " }))",
        "RocqLazy::make(fn() { " + match_of("rocq_force(o)") + " })",
      )
    } else if p.ip_types.is_empty() {
      ("match x {}", "abort(\"rocq: empty type\")")
    } else {
      (match_to("x"), match_of("o"))
    }
    buf.write_string(
      "\npub fn" +
      gen +
      " " +
      conv_to +
      "(" +
      (["x : " + ty] + cs_to).join(", ") +
      ") -> RocqObj {\n  " +
      body_to +
      "\n}\n",
    )
    buf.write_string(
      "\npub fn" +
      gen +
      " " +
      conv_of +
      "(" +
      (["o : RocqObj"] + cs_of).join(", ") +
      ") -> " +
      ty +
      " {\n  " +
      body_of +
      "\n}\n",
    )
  }
  buf.write_string("\n")
  buf.to_string()
}

///|
/// [pp_decl]
fn mb_pp_decl(c : Ctx, conv : Bool, d : @extraction.MlDecl) -> String raise {
  match d {
    Dind(ind) => {
      let buf = StringBuilder()
      for p in ind.ind_packets {
        buf.write_string(mb_pp_packet(c, ind, p, conv))
      }
      buf.to_string()
    }
    Dtype(r, vl, t) => {
      if @extraction.is_inline_custom(r) {
        return ""
      }
      let name = mb_global(c, Type, r)
      let vs = mb_tvars(vl)
      if mb_custom_var(r) is Some(_) {
        return "// type " + name + " (expanded)\n\n"
      }
      match (Some(@extraction.find_type_custom(r)) catch { _ => None }) {
        Some((ids, s)) => {
          let ids = mb_tvars(ids, custom=true)
          let gen = if ids.is_empty() { "" } else { "[" + ids.join(", ") + "]" }
          // the type variables are [$0, $1, ...] or their names
          // or, as in [ExtrMoonBitBasic], appended in brackets
          let body = if s.contains("[") ||
            s == "Unit" ||
            mb_box_variant(s) is Some(_) {
            if s.contains("$") {
              mb_custom_type(s, ids)
            } else {
              s
            }
          } else {
            mb_custom_type(s, ids)
          }
          "pub type " + name + gen + " = " + body + "\n\n"
        }
        None => {
          let gen = if vs.is_empty() { "" } else { "[" + vs.join(", ") + "]" }
          if t is Taxiom && mb_prim_type(r) is Some(pt) {
            "pub type " + name + gen + " = " + mb_custom_type(pt, vs) + "\n\n"
          } else if mb_expand(t) is Tvar(_) {
            "// type " + name + " (expanded)\n\n"
          } else if t is Taxiom {
            "pub type " +
            name +
            gen +
            " = Unit // AXIOM TO BE REALIZED\n\n" +
            (if conv { mb_axiom_convs(c, r, name + gen, vs) } else { "" })
          } else {
            "pub type " + name + gen + " = " + mb_type(c, vs, t) + "\n\n"
          }
        }
      }
    }
    Dterm(r, a, t) => {
      let s = mb_pp_term(c, r, a, t)
      if s == "" {
        s
      } else {
        s + "\n"
      }
    }
    Dfix(rv, defs, typs) => {
      let buf = StringBuilder()
      for i, r in rv {
        let void_ = @extraction.is_inline_custom(r) ||
          (!@extraction.is_custom(r) && defs[i] is MLexn("UNUSED"))
        if !void_ {
          buf.write_string(mb_pp_term(c, r, defs[i], typs[i]) + "\n")
        }
      }
      buf.to_string()
    }
  }
}

///|
fn mb_pp_sel(
  table : @extraction.State,
  conv : Bool,
  sel : @extraction.MlModuleStructure,
  buf : StringBuilder,
) -> Unit raise {
  let c = Ctx(table)
  for e in sel {
    match e.1 {
      SEdecl(d) => buf.write_string(mb_pp_decl(c, conv, d))
      SEmodule({ ml_mod_expr: MEstruct(_, sel), .. }) =>
        mb_pp_sel(table, conv, sel, buf)
      SEmodule({ ml_mod_expr: MEfunctor(_), .. }) => () // unapplied functors are discarded
      SEmodule(_) => abort("MoonBit.pp_module_expr: assert false") // expanded in extract_env
      SEmodtype(_) => () // module types are discarded
    }
  }
}

///|
/// The text as a [Pp]: one [str] per line (MoonBit is sensitive to line
/// breaks, the printed code must not be reformatted).
fn mb_lines(s : String) -> @lib.Pp {
  let mut pp = @lib.mt()
  for line in s.split("\n") {
    pp = pp + @lib.str(line.to_owned()) + @extraction.fnl()
  }
  pp
}

///|
/// The package that the tables of the backend describe: the output
/// directory of a modular extraction ([None]: a single file).
let mb_output : Ref[String?] = Ref(None)

///|
/// Start printing a structure into [out]. The tables are kept between the
/// files of one package only: a single file is self-contained (it must not
/// refer to an inductive printed by an earlier command, see [mb_canon]),
/// and so is each output directory.
fn mb_start_output(out : String?) -> Unit {
  if out is None || out != mb_output.val {
    mb_inds.val = @sorted_map.SortedMap::empty()
    mb_ctors.val = @sorted_map.SortedMap::empty()
    mb_equivs.val = @sorted_map.SortedMap::empty()
    mb_aliases.val = @sorted_map.SortedMap::empty()
    mb_ginfo.val = @sorted_map.SortedMap::empty()
    mb_pure_globals.val = @sorted_map.SortedMap::empty()
    mb_foreign_types.val = @sorted_set.SortedSet::empty()
    mb_module_prefixes.val = @sorted_set.SortedSet::empty()
    mb_type_labels.val = @sorted_set.SortedSet::empty()
    mb_name_owners.val = @hashmap.HashMap([])
  }
  mb_output.val = out
}

///|
/// The type abbreviation given by [Extract Constant r "'a" => "$0"]: MoonBit
/// has no alias of a type parameter.
fn mb_custom_var(r : @extraction.Global) -> (Int32, @extraction.MlType)? {
  if @extraction.is_inline_custom(r) {
    return None
  }
  let (ids, s) = @extraction.find_type_custom(r) catch { _ => return None }
  for i in 0..<ids.length() {
    if s.trim(chars=" ") == "$" + i.to_string() {
      return Some((ids.length(), Tvar(i + 1)))
    }
  }
  None
}

///|
/// [pp_struct]
fn mb_pp_struct(
  table : @extraction.State,
  s : @extraction.MlStructure,
) -> @lib.Pp raise {
  mb_file_has_univ.val = false
  let modular = table.get_modular()
  mb_start_output(
    if modular {
      Some(@extraction.output_directory())
    } else {
      None
    },
  )
  mb_force_univ.val = @sorted_set.SortedSet::empty()
  for e in s {
    if modular && e.0 is MPfile(dp) {
      let p = mb_id(@extraction.string_of_modfile(table.get_table(), dp))
      mb_module_prefixes.val = mb_module_prefixes.val.insert(mb_uncapitalize(p))
    }
    mb_collect_sel(e.1)
  }
  let decls = []
  for e in s {
    mb_defined_sel(e.1, decls)
  }
  while mb_backward_sel(decls) {
    for e in s {
      mb_collect_sel(e.1)
    }
  }
  // the effect-free constants (evaluation order, see moonbit_expr.mbt)
  mb_compute_pure(s)
  let conv = modular || mb_file_has_univ.val
  let buf = StringBuilder()
  mb_closed_start(mb_closed_prefix_of(table, s))
  for e in s {
    let (mp, sel) = e
    table.with_visibility(mp, @list.List([]), table => {
      mb_pp_sel(table, conv, sel, buf)
    })
  }
  buf.write_string(mb_closed_defs(buf.to_string()))
  mb_closed_start("")
  if modular {
    if table.get_phase() is Impl {
      mb_write_runtime()
      mb_write_foreign_cells()
    }
  } else {
    // the runtime parts used by the file
    let text = buf.to_string()
    let obj = text.contains("RocqObj")
    let lazy_ = obj || text.contains("RocqLazy")
    let parray = obj ||
      text.contains("RocqPArray") ||
      text.contains("rocq_parray")
    if lazy_ || parray {
      buf.write_string(mb_runtime(lazy_, obj, parray))
    }
    if !mb_foreign_types.val.is_empty() {
      buf.write_string("\n")
      for t in mb_foreign_types.val {
        buf.write_string(mb_foreign_cell_def(t))
      }
    }
  }
  // drop the final empty lines
  let mut text = buf.to_string()
  while text.has_suffix("\n\n") {
    text = text.clamped_view(end=text.length() - 1).to_owned()
  }
  if text.has_suffix("\n") {
    text = text.clamped_view(end=text.length() - 1).to_owned()
  }
  mb_lines(text)
}

///|
/// The prefix of the shared constants (moonbit_consts.mbt) of the file [s]:
/// its module in a modular extraction, whose files form one package.
fn mb_closed_prefix_of(
  table : @extraction.State,
  s : @extraction.MlStructure,
) -> String {
  match s {
    More((MPfile(dp), _), ..) if table.get_modular() =>
      mb_uncapitalize(
        mb_id(@extraction.string_of_modfile(table.get_table(), dp)),
      )
    _ => "rocq"
  }
}

///|
/// The runtime of a modular extraction, written once in the output
/// directory ([rocq_runtime.mbt]), with a [moon.pkg] if there is none.
fn mb_write_runtime() -> Unit raise {
  let dir = @extraction.output_directory()
  let write = (f : String, s : String) => {
    let ch = @vernac.system_open_out(
      @boot.Filename::concat(dir, f),
      truncate=true,
    )
    (ch.output_string)(s)
    (ch.close)()
  }
  write(
    "rocq_runtime.mbt",
    "// The runtime of the code extracted from Rocq to MoonBit.\n" +
    mb_runtime(true, true, true),
  )
  let pkg = @boot.Filename::concat(dir, "moon.pkg")
  if !@vernac.system_file_exists(pkg) {
    write("moon.pkg", "")
  }
}

///|
/// The cells of the custom types boxed by [RocqObj::Foreign] in a modular
/// extraction: one file per type ([rocq_foreign_T.mbt]), so that the
/// files of the package share them whichever extraction command printed
/// them.
fn mb_write_foreign_cells() -> Unit raise {
  let dir = @extraction.output_directory()
  for t in mb_foreign_types.val {
    let f = "rocq_foreign_" + mb_foreign_mangle(t) + ".mbt"
    let ch = @vernac.system_open_out(
      @boot.Filename::concat(dir, f),
      truncate=true,
    )
    (ch.output_string)(
      "// The cell of a custom type in the universal representation.\n" +
      mb_foreign_cell_def(t),
    )
    (ch.close)()
  }
}

///|
/// [preamble]
fn mb_preamble(
  _table : @extraction.State,
  _mod_name : String,
  comment : @lib.Pp?,
  _used : @sorted_set.SortedSet[@kernel.DirPath],
  _usf : @extraction.UnsafeNeeds,
) -> @lib.Pp {
  @lib.str("// Code extracted from Rocq by the MoonBit backend of extraction.") +
  @extraction.fnl() +
  (match comment {
    None => @lib.mt()
    Some(com) =>
      mb_lines(
        @lib.string_of_ppcmds(com)
        .split("\n")
        .map(l => "// " + l.to_owned())
        .collect()
        .join("\n"),
      )
  }) +
  @extraction.fnl()
}

///|
/// [pp_decl] of the description (an isolated declaration).
fn mb_pp_decl_descr(
  table : @extraction.State,
  d : @extraction.MlDecl,
) -> @lib.Pp raise {
  mb_collect_decl(d)
  let c = Ctx(table)
  let s = mb_pp_decl(c, false, d)
  let mut text = s
  while text.has_suffix("\n") {
    text = text.clamped_view(end=text.length() - 1).to_owned()
  }
  mb_lines(text)
}

///|
/// [file_naming]
fn mb_file_naming(state : @extraction.State, mp : @kernel.DirPath) -> String {
  @extraction.file_of_modfile(state.get_table(), mp)
}

///|
/// [id_of_filename]
fn mb_id_of_filename(f : String) -> String raise {
  match @clib.Unicode::ident_refutation(f) {
    None => f
    Some(_) =>
      @lib.user_err(
        @lib.str("Extraction: provided filename is not a valid identifier"),
      )
  }
}

///|
/// The description of the MoonBit language.
pub let moonbit_descr : @extraction.LanguageDescr[@extraction.State] = {
  keywords: moonbit_keywords,
  file_suffix: ".mbt",
  file_naming: (s, mp) => mb_file_naming(s, mp),
  preamble: (t, n, c, u, usf) => mb_preamble(t, n, c, u, usf),
  pp_struct: (t, s) => mb_pp_struct(t, s),
  sig_suffix: None,
  sig_preamble: (_, _, _, _, _) => @lib.mt(),
  pp_sig: (_, _) => @lib.mt(),
  pp_decl: (t, d) => mb_pp_decl_descr(t, d),
  unquote: s => s,
  upper_types: true,
  char_type: Some("Char"),
  string_type: Some("String"),
  modular: true,
  id_of_filename: f => mb_id_of_filename(f),
}

///|
/// Is [t] an enumeration (an inductive type whose constructors are all
/// constant)? A top-level [let] of such a type, used from another package,
/// crashes the wasm-gc linker of moonc (v1.0.0-rc2): such constants are
/// printed as functions [name()].
fn mb_const_enum_type(t : @extraction.MlType) -> Bool {
  match mb_expand(t) {
    Tglob(r, _) =>
      match mb_inds.val.get(r) {
        Some(ii) => {
          let p = ii.ind.ind_packets[ii.packet]
          !@extraction.is_custom(r) &&
          !(ii.ind.ind_kind is (Singleton | Coinductive)) &&
          p.ip_types.length() > 0 &&
          p.ip_types.iter().all(l => l.is_empty())
        }
        None => false
      }
    _ => false
  }
}

///|
/// The conversions of an unrealized axiom type (represented by [Unit]).
fn mb_axiom_convs(
  c : Ctx,
  r : @extraction.Global,
  ty : String,
  vs : Array[String],
) -> String raise {
  let gen = if vs.is_empty() { "" } else { "[" + vs.join(", ") + "]" }
  let cs = []
  for i, v in vs {
    cs.push("t" + (i + 1).to_string() + " : (" + v + ") -> RocqObj")
    cs.push("o" + (i + 1).to_string() + " : (RocqObj) -> " + v)
  }
  let extra = cs.map(x => ", " + x).join("")
  "pub fn" +
  gen +
  " " +
  mb_conv_name(c, r, true) +
  "(x : " +
  ty +
  extra +
  ") -> RocqObj {\n  ignore(x)\n  RocqObj::U\n}\n\n" +
  "pub fn" +
  gen +
  " " +
  mb_conv_name(c, r, false) +
  "(o : RocqObj" +
  extra +
  ") -> " +
  ty +
  " {\n  ignore(o)\n  ()\n}\n\n"
}
