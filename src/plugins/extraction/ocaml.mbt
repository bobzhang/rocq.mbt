// Port of plugins/extraction/ocaml.ml (+ ocaml.mli): production of OCaml
// syntax.
//
// Deviations:
// - Every top-level item is prefixed with [ocaml_] (naming convention of
//   the package, see miniml.mbt), except [ocaml_descr]: Ocaml's own
//   [pp_global] is [ocaml_pp_global], [pp_Dfix] is [ocaml_pp_Dfix], ...
// - The printers raise (the errors of [Common.pp_global], [user_err]).
//   [Impossible] (pp_record_proj) and [Not_found] (pp_ifthenelse,
//   is_bool_patt, pp_callback, find_type_custom) are caught where OCaml
//   catches them ([Not_found] is [@clib.NotFound]); elsewhere
//   [find_custom]'s [Not_found] propagates. [assert false], [assert], the
//   partial [List.hd] / [List.tl] / [List.nth] / [List.combine] /
//   [List.sep_last] whose conditions are invariants of the callers abort;
//   [String.get] raises [Invalid_argument] (see [ocaml_string_get]).
// - Evaluation order ("Beware of the side-effects of [pp_global] and
//   [pp_modname]" below). Where OCaml evaluates the operands of [++] (and
//   the components of a pair) right to left and several of them have
//   effects (the renaming tables and the visible environment updated by
//   [pp_global] / [pp_modname], warnings, errors), the right ones are
//   computed first; the [let]s of upstream are kept in their order.
// - Strings: the tests on custom strings of [is_infix] / [get_infix] look
//   at ASCII characters only, where MoonBit's code units coincide with
//   OCaml's bytes. [String.trim] is [ocaml_string_trim].
// - [Uint63.compile], [Float64.compile], [Pstring.compile] are
//   [@kernel.uint63_compile], [@kernel.float64_compile],
//   [@kernel.pstring_compile].
// - The list/array combinators of [Pp] are the error-polymorphic [bk_*]
//   of pp_raise.mbt.

// Some utility functions.

///|
/// [pp_tvar id]
fn ocaml_pp_tvar(id : String) -> @lib.Pp {
  @lib.str("'" + id)
}

///|
/// [pp_abst l]
fn ocaml_pp_abst(l : @list.List[String]) -> @lib.Pp {
  match l {
    Empty => @lib.mt()
    l =>
      @lib.str("fun ") +
      @lib.prlist_with_sep(() => @lib.str(" "), @lib.str, l) +
      @lib.str(" ->") +
      @lib.spc()
  }
}

///|
/// [pp_parameters l]
fn ocaml_pp_parameters(l : @list.List[String]) -> @lib.Pp {
  pp_boxed_tuple(ocaml_pp_tvar, l) + space_if(!l.is_empty())
}

///|
/// [pp_string_parameters l]
fn ocaml_pp_string_parameters(l : @list.List[String]) -> @lib.Pp {
  pp_boxed_tuple(@lib.str, l) + space_if(!l.is_empty())
}

///|
/// [pp_letin pat def body]
fn ocaml_pp_letin(pat : @lib.Pp, def : @lib.Pp, body : @lib.Pp) -> @lib.Pp {
  let fstline = @lib.str("let ") + pat + @lib.str(" =") + @lib.spc() + def
  @lib.hv(
    0,
    @lib.hv(0, @lib.hov(2, fstline) + @lib.spc() + @lib.str("in")) +
    @lib.spc() +
    @lib.hov(0, body),
  )
}

// Ocaml renaming issues.

///|
/// [keywords]
let ocaml_keywords : @sorted_set.SortedSet[String] = @sorted_set.SortedSet([
  "and", "as", "assert", "begin", "class", "constraint", "do", "done", "downto",
  "effect", "else", "end", "exception", "external", "false", "for", "fun", "function",
  "functor", "if", "in", "include", "inherit", "initializer", "lazy", "let", "match",
  "method", "module", "mutable", "new", "nonrec", "object", "of", "open", "or", "parser",
  "private", "rec", "sig", "struct", "then", "to", "true", "try", "type", "val",
  "virtual", "when", "while", "with", "mod", "land", "lor", "lxor", "lsl", "lsr",
  "asr", "unit", "_", "__",
])

// Note: do not shorten [str "foo" ++ fnl ()] into [str "foo\n"], the '\n'
// character interacts badly with the Format boxing mechanism

///|
/// [pp_open table dp]
fn ocaml_pp_open(table : State, dp : @kernel.DirPath) -> @lib.Pp {
  @lib.str("open " + string_of_modfile(table.get_table(), dp)) + fnl()
}

///|
/// [pp_comment s]
fn ocaml_pp_comment(s : @lib.Pp) -> @lib.Pp {
  @lib.str("(* ") + @lib.hov(0, s) + @lib.str(" *)")
}

///|
/// [pp_header_comment]
fn ocaml_pp_header_comment(c : @lib.Pp?) -> @lib.Pp {
  match c {
    None => @lib.mt()
    Some(com) => ocaml_pp_comment(com) + fnl2()
  }
}

///|
/// [then_nl pp]
fn ocaml_then_nl(pp : @lib.Pp) -> @lib.Pp {
  if @lib.ismt(pp) {
    @lib.mt()
  } else {
    pp + fnl()
  }
}

///|
/// [pp_tdummy usf]
fn ocaml_pp_tdummy(usf : UnsafeNeeds) -> @lib.Pp {
  if usf.tdummy || usf.tunknown {
    @lib.str("type __ = Obj.t") + fnl()
  } else {
    @lib.mt()
  }
}

///|
/// [pp_mldummy usf]
fn ocaml_pp_mldummy(usf : UnsafeNeeds) -> @lib.Pp {
  if usf.mldummy {
    @lib.str("let __ = let rec f _ = Obj.repr f in Obj.repr f") + fnl()
  } else {
    @lib.mt()
  }
}

///|
/// [preamble table _ comment used_modules usf]
fn ocaml_preamble(
  table : State,
  _mod_name : String,
  comment : @lib.Pp?,
  used_modules : @sorted_set.SortedSet[@kernel.DirPath],
  usf : UnsafeNeeds,
) -> @lib.Pp {
  ocaml_pp_header_comment(comment) +
  ocaml_then_nl(
    @lib.prlist(
      o => ocaml_pp_open(table, o),
      @list.List(used_modules.to_array()),
    ),
  ) +
  ocaml_then_nl(ocaml_pp_tdummy(usf) + ocaml_pp_mldummy(usf))
}

///|
/// [sig_preamble table _ comment used_modules usf]
fn ocaml_sig_preamble(
  table : State,
  _mod_name : String,
  comment : @lib.Pp?,
  used_modules : @sorted_set.SortedSet[@kernel.DirPath],
  usf : UnsafeNeeds,
) -> @lib.Pp {
  ocaml_pp_header_comment(comment) +
  ocaml_then_nl(
    @lib.prlist(
      o => ocaml_pp_open(table, o),
      @list.List(used_modules.to_array()),
    ),
  ) +
  ocaml_then_nl(ocaml_pp_tdummy(usf))
}

// The pretty-printer for Ocaml syntax

// Beware of the side-effects of [pp_global] and [pp_modname]. They are
// used to update table of content for modules. Many [let] below should not
// be altered since they force evaluation order.

///|
/// [str_global_with_key table k key r]
fn ocaml_str_global_with_key(
  table : State,
  k : Kind,
  key : @kernel.KerName,
  r : Global,
) -> String raise {
  if is_inline_custom(r) {
    find_custom(r)
  } else {
    pp_global_with_key(table, k, key, r)
  }
}

///|
/// [str_global table k r]
fn ocaml_str_global(table : State, k : Kind, r : Global) -> String raise {
  ocaml_str_global_with_key(table, k, repr_of_r(r), r)
}

///|
/// [pp_global_with_key table k key r]
fn ocaml_pp_global_with_key(
  table : State,
  k : Kind,
  key : @kernel.KerName,
  r : Global,
) -> @lib.Pp raise {
  @lib.str(ocaml_str_global_with_key(table, k, key, r))
}

///|
/// [pp_global table k r]
fn ocaml_pp_global(table : State, k : Kind, r : Global) -> @lib.Pp raise {
  @lib.str(ocaml_str_global(table, k, r))
}

///|
/// [pp_global_name table k r]
fn ocaml_pp_global_name(table : State, k : Kind, r : Global) -> @lib.Pp raise {
  @lib.str(pp_global(table, k, r))
}

///|
/// [pp_modname table mp]
fn ocaml_pp_modname(table : State, mp : @kernel.ModPath) -> @lib.Pp raise {
  @lib.str(pp_module(table, mp))
}

// grammar from OCaml 4.06 manual, "Prefix and infix symbols"

///|
/// [infix_symbols]
let ocaml_infix_symbols : Array[Char] = [
  '=', '<', '>', '@', '^', ';', '&', '+', '-', '*', '/', '$', '%',
]

///|
/// [operator_chars]
let ocaml_operator_chars : Array[Char] = [
  '!', '$', '%', '&', '*', '+', '-', '.', '/', ':', '<', '=', '>', '?', '@', '^',
  '|', '~',
]

// infix ops in OCaml, but disallowed by preceding grammar

///|
/// [builtin_infixes]
let ocaml_builtin_infixes : Array[String] = ["::", ","]

///|
/// [s.[i]] (a code unit; ASCII characters only are compared). Out of
/// bounds, OCaml's noncritical [Invalid_argument "index out of bounds"]
/// (a custom string ["( )"] makes [is_infix] read the first character of
/// an empty string).
fn ocaml_string_get(s : String, i : Int32) -> Char raise {
  if i < 0 || i >= s.length() {
    raise @clib.InvalidArgument("index out of bounds")
  }
  s.code_unit_at(i).to_int().unsafe_to_char()
}

///|
/// [substring_all_opchars s start stop] (its callers pass [1 <= start] and
/// [stop = String.length s]: the indices are in bounds)
fn ocaml_substring_all_opchars(s : String, start : Int32, stop : Int32) -> Bool {
  for i = start; i < stop; i = i + 1 {
    let c = s.code_unit_at(i).to_int().unsafe_to_char()
    if !ocaml_operator_chars.contains(c) {
      return false
    }
  }
  true
}

///|
/// [String.trim s]: removes the leading and trailing [' '], ['\012'],
/// ['\n'], ['\r'], ['\t'].
fn ocaml_string_trim(s : String) -> String {
  let is_space = (c : UInt16) => {
    c == ' ' || c == '\u{0C}' || c == '\n' || c == '\r' || c == '\t'
  }
  let len = s.length()
  let mut i = 0
  while i < len && is_space(s.code_unit_at(i)) {
    i = i + 1
  }
  let mut j = len - 1
  while j >= i && is_space(s.code_unit_at(j)) {
    j = j - 1
  }
  if i == 0 && j == len - 1 {
    s
  } else if j < i {
    ""
  } else {
    s.exact_view(start=i, end=j + 1).to_owned()
  }
}

///|
/// [is_infix r]
fn ocaml_is_infix(r : Global) -> Bool raise {
  is_inline_custom(r) &&
  ({
    let s = find_custom(r)
    let len = s.length()
    len >= 3 &&
    // parenthesized
    ocaml_string_get(s, 0) == '(' &&
    ocaml_string_get(s, len - 1) == ')' &&
    ({
      let inparens = ocaml_string_trim(
        s.exact_view(start=1, end=len - 1).to_owned(),
      )
      let inparens_len = inparens.length()
      // either, begins with infix symbol, any remainder is all operator chars
      (
        ocaml_infix_symbols.contains(ocaml_string_get(inparens, 0)) &&
        ocaml_substring_all_opchars(inparens, 1, inparens_len)
      ) ||
      // or, starts with #, at least one more char, all are operator chars
      (
        ocaml_string_get(inparens, 0) == '#' &&
        inparens_len >= 2 &&
        ocaml_substring_all_opchars(inparens, 1, inparens_len)
      ) ||
      // or, is an OCaml built-in infix
      ocaml_builtin_infixes.contains(inparens)
    })
  })
}

///|
/// [get_infix r]
fn ocaml_get_infix(r : Global) -> String raise {
  let s = find_custom(r)
  if s.length() < 2 {
    abort("String.sub: invalid argument")
  }
  s.exact_view(start=1, end=s.length() - 1).to_owned()
}

///|
/// [get_ind r]
fn ocaml_get_ind(r : Global) -> Global {
  match r.glob {
    IndRef(_) => r
    ConstructRef(c) => { glob: IndRef(c.ind), inst: r.inst, }
    _ => abort("Ocaml.get_ind: assert false")
  }
}

///|
/// [kn_of_ind r]
fn ocaml_kn_of_ind(r : Global) -> @kernel.KerName {
  match r.glob {
    IndRef(ind) => ind.mind.user
    _ => abort("Ocaml.kn_of_ind: assert false")
  }
}

///|
/// [pp_one_field table r i f]
fn ocaml_pp_one_field(
  table : State,
  r : Global,
  i : Int32,
  f : Global?,
) -> @lib.Pp raise {
  match f {
    Some(r_) =>
      ocaml_pp_global_with_key(
        table,
        Term,
        ocaml_kn_of_ind(ocaml_get_ind(r)),
        r_,
      )
    None =>
      ocaml_pp_global(table, Type, ocaml_get_ind(r)) +
      @lib.str("__") +
      @lib.int(i)
  }
}

///|
/// [pp_field table r fields i]
fn ocaml_pp_field(
  table : State,
  r : Global,
  fields : @list.List[Global?],
  i : Int32,
) -> @lib.Pp raise {
  ocaml_pp_one_field(table, r, i, mlu_list_nth(fields, i))
}

///|
/// [pp_fields table r fields]
fn ocaml_pp_fields(
  table : State,
  r : Global,
  fields : @list.List[Global?],
) -> @list.List[@lib.Pp] raise {
  fields.mapi((i, f) => ocaml_pp_one_field(table, r, i, f))
}

///|
/// [List.nth l i] ([None] for [Failure _]).
fn[A] ocaml_list_nth_opt(l : @list.List[A], i : Int32) -> A? {
  if i < 0 {
    abort("List.nth: invalid argument")
  }
  l.nth(i)
}

///|
/// [List.hd]
fn[A] ocaml_list_hd(l : @list.List[A]) -> A {
  match l {
    More(x, ..) => x
    Empty => abort("List.hd: empty list")
  }
}

///|
/// [List.tl]
fn[A] ocaml_list_tl(l : @list.List[A]) -> @list.List[A] {
  match l {
    More(_, tail~) => tail
    Empty => abort("List.tl: empty list")
  }
}

// Pretty-printing of types. [par] is a boolean indicating whether
// parentheses are needed or not.

///|
/// [pp_type table par vl t]
fn ocaml_pp_type(
  table : State,
  par : Bool,
  vl : @list.List[String],
  t : MlType,
) -> @lib.Pp raise {
  @lib.hov(0, ocaml_pp_type_rec(table, vl, par, t))
}

///|
/// The [pp_rec] of [pp_type].
fn ocaml_pp_type_rec(
  table : State,
  vl : @list.List[String],
  par : Bool,
  t : MlType,
) -> @lib.Pp raise {
  match t {
    Tmeta(_) | TvarPrime(_) | Taxiom => abort("Ocaml.pp_type: assert false")
    Tvar(i) =>
      match ocaml_list_nth_opt(vl, i - 1) {
        Some(id) => ocaml_pp_tvar(id)
        None => @lib.str("'a") + @lib.int(i)
      }
    Tglob(r, More(a1, tail=More(a2, tail=Empty))) if ocaml_is_infix(r) => {
      // OCaml evaluates the operands of [++] right to left
      let p2 = ocaml_pp_type_rec(table, vl, true, a2)
      let inf = ocaml_get_infix(r)
      let p1 = ocaml_pp_type_rec(table, vl, true, a1)
      pp_par(par, p1 + @lib.str(inf) + p2)
    }
    Tglob(r, Empty) => ocaml_pp_global(table, Type, r)
    Tglob(gr, l) if !keep_singleton() &&
      @library.check_ref(sig_type_name, gr.glob) =>
      pp_tuple_light((par, t) => ocaml_pp_type_rec(table, vl, par, t), l)
    Tglob(r, l) => {
      // OCaml evaluates the operands of [++] right to left
      let pg = ocaml_pp_global(table, Type, r)
      pp_tuple_light((par, t) => ocaml_pp_type_rec(table, vl, par, t), l) +
      @lib.spc() +
      pg
    }
    Tarr(t1, t2) => {
      // OCaml evaluates the operands of [++] right to left
      let p2 = ocaml_pp_type_rec(table, vl, false, t2)
      let p1 = ocaml_pp_type_rec(table, vl, true, t1)
      pp_par(par, p1 + @lib.spc() + @lib.str("->") + @lib.spc() + p2)
    }
    Tdummy(_) => @lib.str("__")
    Tunknown => @lib.str("__")
  }
}

// Pretty-printing of expressions. [par] indicates whether parentheses are
// needed or not. [env] is the list of names for the de Bruijn variables.
// [args] is the list of collected arguments (already pretty-printed).

///|
/// [is_bool_patt p s]
fn ocaml_is_bool_patt(p : MlPattern, s : String) -> Bool {
  let r = match p {
    Pusual(r) => r
    Pcons(r, Empty) => r
    _ => return false
  }
  let c = find_custom(r) catch { @clib.NotFound => return false }
  c == s
}

///|
/// [is_ifthenelse pv]
fn ocaml_is_ifthenelse(pv : Array[MlBranch]) -> Bool {
  match pv {
    [(Empty, p1, _), (Empty, p2, _)] =>
      ocaml_is_bool_patt(p1, "true") && ocaml_is_bool_patt(p2, "false")
    _ => false
  }
}

///|
/// [expr_needs_par]
fn ocaml_expr_needs_par(t : MlAst) -> Bool {
  match t {
    MLlam(_) => true
    MLcase(_, _, [_]) => false
    MLcase(_, _, pv) => !ocaml_is_ifthenelse(pv)
    _ => false
  }
}

///|
/// [pp_expr table par env args t]
fn ocaml_pp_expr(
  table : State,
  par : Bool,
  env : Env,
  args : @list.List[@lib.Pp],
  t : MlAst,
) -> @lib.Pp raise {
  let apply = (st : @lib.Pp) => pp_apply(st, par, args)
  let apply2 = (st : @lib.Pp) => pp_apply2(st, par, args)
  let nil : @list.List[@lib.Pp] = @list.List([])
  match t {
    MLrel(n) => {
      let id = get_db_name(n, env)
      // Try to survive to the occurrence of a Dummy rel.
      // TODO: we should get rid of this hack (cf. #592)
      let id = if id == dummy_name { "__" } else { id }
      apply(@lib.str(id))
    }
    MLapp(f, args_) => {
      let stl = args_.map(a => ocaml_pp_expr(table, true, env, nil, a))
      ocaml_pp_expr(table, par, env, stl + args, f)
    }
    MLlam(_) as a => {
      let (fl, a_) = collect_lams(a)
      let fl = fl.map(id_of_mlid)
      let (fl, env_) = push_vars(fl, env)
      let st = ocaml_pp_abst(fl.rev()) +
        ocaml_pp_expr(table, false, env_, nil, a_)
      apply2(st)
    }
    MLletin(id, a1, a2) => {
      let (i, env_) = push_vars(@list.List([id_of_mlid(id)]), env)
      let pp_id = @lib.str(ocaml_list_hd(i))
      let pp_a1 = ocaml_pp_expr(table, false, env, nil, a1)
      let pp_a2 = ocaml_pp_expr(
        table,
        !par && ocaml_expr_needs_par(a2),
        env_,
        nil,
        a2,
      )
      @lib.hv(0, apply2(ocaml_pp_letin(pp_id, pp_a1, pp_a2)))
    }
    MLglob(r) => apply(ocaml_pp_global(table, Term, r))
    MLfix(i, ids, defs) => {
      let (ids_, env_) = push_vars(@list.List(ids).rev(), env)
      ocaml_pp_fix(table, par, env_, i, (ids_.rev().to_array(), defs), args)
    }
    MLexn(s) =>
      // An [MLexn] may be applied, but I don't really care.
      pp_par(
        par,
        @lib.str("assert false") + @lib.spc() + @lib.str("(* " + s + " *)"),
      )
    MLdummy(k) =>
      // An [MLdummy] may be applied, but I don't really care.
      match msg_of_implicit(k) {
        "" => @lib.str("__")
        s => @lib.str("__") + @lib.spc() + @lib.str("(* " + s + " *)")
      }
    MLmagic(a) =>
      pp_apply(
        @lib.str("Obj.magic"),
        par,
        args.prepend(ocaml_pp_expr(table, true, env, nil, a)),
      )
    MLaxiom(s) =>
      pp_par(
        par,
        @lib.str("failwith \"AXIOM TO BE REALIZED (") +
        @lib.str(s) +
        @lib.str(")\""),
      )
    MLcons(_, r, a) as c => {
      if !args.is_empty() {
        abort("Ocaml.pp_expr: assert (List.is_empty args)")
      }
      ocaml_pp_cons(table, par, env, c, r, a)
    }
    MLtuple(l) => {
      if !args.is_empty() {
        abort("Ocaml.pp_expr: assert (List.is_empty args)")
      }
      pp_boxed_tuple(x => ocaml_pp_expr(table, true, env, nil, x), l)
    }
    MLcase(_, t, pv) if is_custom_match(pv) => {
      if !is_regular_match(pv) {
        @lib.user_err(
          @lib.str("Cannot mix yet user-given match and general patterns."),
        )
      }
      let mkfun = (tr : MlBranch) => {
        let (ids, _, e) = tr
        if !ids.is_empty() {
          named_lams(ids.rev(), e)
        } else {
          dummy_lams(ast_lift(1, e), 1)
        }
      }
      let pp_branch = (tr : MlBranch) => {
        ocaml_pp_expr(table, true, env, nil, mkfun(tr)) + fnl()
      }
      // OCaml evaluates the operands of [++] right to left
      let pt = ocaml_pp_expr(table, true, env, nil, t)
      let pbr = bk_prvect(pp_branch, pv)
      let inner = @lib.str(find_custom_match(pv)) + fnl() + pbr + pt
      apply2(@lib.hov(2, inner))
    }
    MLcase(typ, t, pv) => {
      let head = if !is_coinductive_type(table.get_table(), typ) {
        ocaml_pp_expr(table, false, env, nil, t)
      } else {
        @lib.str("Lazy.force") +
        @lib.spc() +
        ocaml_pp_expr(table, true, env, nil, t)
      }
      // First, can this match be printed as a mere record projection ?
      let proj = Some(ocaml_pp_record_proj(table, par, env, typ, t, pv, args)) catch {
        Impossible => None
        e => raise e
      }
      match proj {
        Some(p) => p
        None =>
          // Second, can this match be printed as a let-in ?
          if pv.length() == 1 {
            let (s1, s2) = ocaml_pp_one_pat(table, env, pv[0])
            @lib.hv(0, apply2(ocaml_pp_letin(s1, head, s2)))
          } else {
            // Third, can this match be printed as [if ... then ... else] ?
            apply2(ocaml_pp_ifthenelse(table, env, head, pv)) catch {
              @clib.NotFound =>
                // Otherwise, standard match
                apply2(
                  @lib.v(
                    0,
                    @lib.str("match ") +
                    head +
                    @lib.str(" with") +
                    fnl() +
                    ocaml_pp_pat(table, env, pv),
                  ),
                )
              e => raise e
            }
          }
      }
    }
    MLuint(i) => {
      if !args.is_empty() {
        abort("Ocaml.pp_expr: assert (args=[])")
      }
      @lib.str("(") + @lib.str(@kernel.uint63_compile(i)) + @lib.str(")")
    }
    MLfloat(f) => {
      if !args.is_empty() {
        abort("Ocaml.pp_expr: assert (args=[])")
      }
      @lib.str("(") + @lib.str(@kernel.float64_compile(f)) + @lib.str(")")
    }
    MLstring(s) => {
      if !args.is_empty() {
        abort("Ocaml.pp_expr: assert (args=[])")
      }
      @lib.str("(") + @lib.str(@kernel.pstring_compile(s)) + @lib.str(")")
    }
    MLparray(t, def) => {
      if !args.is_empty() {
        abort("Ocaml.pp_expr: assert (args=[])")
      }
      let tuple = bk_prlist_with_sep(
        @lib.pr_semicolon,
        x => ocaml_pp_expr(table, true, env, nil, x),
        @list.List(t),
      )
      let def = ocaml_pp_expr(table, true, env, nil, def)
      @lib.str("(ExtrNative.of_array [|") +
      tuple +
      @lib.str("|]") +
      @lib.spc() +
      def +
      @lib.str(")")
    }
  }
}

///|
/// The [MLcons] case of [pp_expr].
fn ocaml_pp_cons(
  table : State,
  par : Bool,
  env : Env,
  c : MlAst,
  r : Global,
  a : @list.List[MlAst],
) -> @lib.Pp raise {
  let nil : @list.List[@lib.Pp] = @list.List([])
  if is_native_char(c) {
    return pp_native_char(c)
  }
  if is_native_string(c) {
    return pp_native_string(c)
  }
  match a {
    More(a1, tail=More(a2, tail=Empty)) if ocaml_is_infix(r) => {
      let pp = (x : MlAst) => ocaml_pp_expr(table, true, env, nil, x)
      // OCaml evaluates the operands of [++] right to left
      let p2 = pp(a2)
      let inf = ocaml_get_infix(r)
      let p1 = pp(a1)
      pp_par(par, p1 + @lib.str(inf) + p2)
    }
    _ if is_coinductive(table.get_table(), r) => {
      let ne = !a.is_empty()
      let tuple = space_if(ne) +
        pp_tuple(x => ocaml_pp_expr(table, true, env, nil, x), a)
      pp_par(
        par,
        @lib.str("lazy ") + pp_par(ne, ocaml_pp_global(table, Cons, r) + tuple),
      )
    }
    Empty => ocaml_pp_global(table, Cons, r)
    _ => {
      let fds = get_record_fields(table.get_table(), r)
      if !fds.is_empty() {
        // OCaml evaluates the components of the pair right to left
        let pargs = a.map(x => ocaml_pp_expr(table, true, env, nil, x))
        let pfields = ocaml_pp_fields(table, r, fds)
        ocaml_pp_record_pat(pfields, pargs)
      } else {
        let tuple = pp_tuple(x => ocaml_pp_expr(table, true, env, nil, x), a)
        if ocaml_str_global(table, Cons, r).is_empty() { // hack Extract Inductive prod
          tuple
        } else {
          pp_par(par, ocaml_pp_global(table, Cons, r) + @lib.spc() + tuple)
        }
      }
    }
  }
}

///|
/// [pp_record_proj table par env typ t pv args]: can a match be printed as
/// a mere record projection ?
fn ocaml_pp_record_proj(
  table : State,
  par : Bool,
  env : Env,
  typ : MlType,
  t : MlAst,
  pv : Array[MlBranch],
  args : @list.List[@lib.Pp],
) -> @lib.Pp raise {
  let fields = record_fields_of_type(table.get_table(), typ)
  if fields.is_empty() {
    raise Impossible
  }
  if pv.length() != 1 {
    raise Impossible
  }
  if has_deep_pattern(pv) {
    raise Impossible
  }
  let (ids, pat, body) = pv[0]
  let n = ids.length()
  let no_patvar = (a : @list.List[MlAst]) => {
    !a.any(x => ast_occurs_itvl(1, n, x))
  }
  let (rel_i, a) = match body {
    MLrel(i) | MLmagic(MLrel(i)) if i <= n => (i, @list.List([]))
    MLapp(MLrel(i), a)
    | MLmagic(MLapp(MLrel(i), a))
    | MLapp(MLmagic(MLrel(i)), a) if i <= n && no_patvar(a) => (i, a)
    _ => raise Impossible
  }
  let magic = body is (MLmagic(_) | MLapp(MLmagic(_), _))
  fn lookup_rel(
    i : Int32,
    idx : Int32,
    l : @list.List[MlPattern],
  ) -> Int32 raise {
    match l {
      More(Prel(j), tail=l) =>
        if i == j {
          idx
        } else {
          lookup_rel(i, idx + 1, l)
        }
      More(Pwild, tail=l) => lookup_rel(i, idx + 1, l)
      _ => raise Impossible
    }
  }

  let (r, idx) = match pat {
    Pusual(r) => (r, n - rel_i)
    Pcons(r, l) => (r, lookup_rel(rel_i, 0, l))
    _ => raise Impossible
  }
  if ocaml_is_infix(r) {
    raise Impossible
  }
  let env_ = push_vars(ids.rev_map(id_of_mlid), env).1
  let pp_args = a.map(x => ocaml_pp_expr(table, true, env_, @list.List([]), x)) +
    args
  // OCaml evaluates the operands of [++] right to left
  let pf = ocaml_pp_field(table, r, fields, idx)
  let pp_head = ocaml_pp_expr(table, true, env, @list.List([]), t) +
    @lib.str(".") +
    pf
  if magic {
    pp_apply(@lib.str("Obj.magic"), par, pp_args.prepend(pp_head))
  } else {
    pp_apply(pp_head, par, pp_args)
  }
}

///|
/// [List.combine l1 l2]
fn[A, B] ocaml_list_combine(
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> @list.List[(A, B)] {
  if l1.length() != l2.length() {
    abort("List.combine: invalid argument")
  }
  l1.zip(l2)
}

///|
/// [pp_record_pat (fields, args)]
fn ocaml_pp_record_pat(
  fields : @list.List[@lib.Pp],
  args : @list.List[@lib.Pp],
) -> @lib.Pp {
  @lib.str("{ ") +
  @lib.prlist_with_sep(
    () => @lib.str(";") + @lib.spc(),
    (fa : (@lib.Pp, @lib.Pp)) => fa.0 + @lib.str(" =") + @lib.spc() + fa.1,
    ocaml_list_combine(fields, args),
  ) +
  @lib.str(" }")
}

///|
/// [pp_cons_pat table r ppl]
fn ocaml_pp_cons_pat(
  table : State,
  r : Global,
  ppl : @list.List[@lib.Pp],
) -> @lib.Pp raise {
  if ocaml_is_infix(r) && ppl.length() == 2 {
    ocaml_list_hd(ppl) +
    @lib.str(ocaml_get_infix(r)) +
    ocaml_list_hd(ocaml_list_tl(ppl))
  } else {
    let fields = get_record_fields(table.get_table(), r)
    if !fields.is_empty() {
      ocaml_pp_record_pat(ocaml_pp_fields(table, r, fields), ppl)
    } else if ocaml_str_global(table, Cons, r).is_empty() {
      pp_boxed_tuple(x => x, ppl) // Hack Extract Inductive prod
    } else {
      ocaml_pp_global(table, Cons, r) +
      space_if(!ppl.is_empty()) +
      pp_boxed_tuple(x => x, ppl)
    }
  }
}

///|
/// [pp_gen_pat table ids env p]
fn ocaml_pp_gen_pat(
  table : State,
  ids : @list.List[String],
  env : Env,
  p : MlPattern,
) -> @lib.Pp raise {
  match p {
    Pcons(r, l) =>
      ocaml_pp_cons_pat(
        table,
        r,
        l.map(p => ocaml_pp_gen_pat(table, ids, env, p)),
      )
    Pusual(r) => ocaml_pp_cons_pat(table, r, ids.map(@lib.str))
    Ptuple(l) => pp_boxed_tuple(p => ocaml_pp_gen_pat(table, ids, env, p), l)
    Pwild => @lib.str("_")
    Prel(n) => @lib.str(get_db_name(n, env))
  }
}

///|
/// [pp_ifthenelse table env expr pv] ([Not_found] if not an
/// [if ... then ... else]).
fn ocaml_pp_ifthenelse(
  table : State,
  env : Env,
  expr : @lib.Pp,
  pv : Array[MlBranch],
) -> @lib.Pp raise {
  match pv {
    [(Empty, tru, the), (Empty, fal, els)] if ocaml_is_bool_patt(tru, "true") &&
      ocaml_is_bool_patt(fal, "false") => {
      // OCaml evaluates the operands of [++] right to left
      let pels = ocaml_pp_expr(
        table,
        ocaml_expr_needs_par(els),
        env,
        @list.List([]),
        els,
      )
      let pthe = ocaml_pp_expr(
        table,
        ocaml_expr_needs_par(the),
        env,
        @list.List([]),
        the,
      )
      @lib.hv(
        0,
        @lib.hov(2, @lib.str("if ") + expr) +
        @lib.spc() +
        @lib.hov(2, @lib.str("then ") + @lib.hov(2, pthe)) +
        @lib.spc() +
        @lib.hov(2, @lib.str("else ") + @lib.hov(2, pels)),
      )
    }
    _ => raise @clib.NotFound
  }
}

///|
/// [pp_one_pat table env (ids,p,t)]
fn ocaml_pp_one_pat(
  table : State,
  env : Env,
  br : MlBranch,
) -> (@lib.Pp, @lib.Pp) raise {
  let (ids, p, t) = br
  let (ids_, env_) = push_vars(ids.rev_map(id_of_mlid), env)
  // OCaml evaluates the components of the pair right to left
  let s2 = ocaml_pp_expr(
    table,
    ocaml_expr_needs_par(t),
    env_,
    @list.List([]),
    t,
  )
  let s1 = ocaml_pp_gen_pat(table, ids_.rev(), env_, p)
  (s1, s2)
}

///|
/// [pp_pat table env pv]
fn ocaml_pp_pat(
  table : State,
  env : Env,
  pv : Array[MlBranch],
) -> @lib.Pp raise {
  bk_prvecti(
    (i, x) => {
      let (s1, s2) = ocaml_pp_one_pat(table, env, x)
      @lib.hv(
        2,
        @lib.hov(4, @lib.str("| ") + s1 + @lib.str(" ->")) +
        @lib.spc() +
        @lib.hov(2, s2),
      ) +
      (if i == pv.length() - 1 { @lib.mt() } else { fnl() })
    },
    pv,
  )
}

///|
/// [pp_function table env t]
fn ocaml_pp_function(table : State, env : Env, t : MlAst) -> @lib.Pp raise {
  let (bl, t_) = collect_lams(t)
  let (bl, env_) = push_vars(bl.map(id_of_mlid), env)
  match t_ {
    MLcase(Tglob(r, _), MLrel(1), pv) if !is_coinductive(table.get_table(), r) &&
      get_record_fields(table.get_table(), r).is_empty() &&
      !is_custom_match(pv) =>
      if !ast_occurs(1, MLcase(Tunknown, MLaxiom(""), pv)) {
        pr_binding(ocaml_list_tl(bl).rev()) +
        @lib.str(" = function") +
        fnl() +
        @lib.v(0, ocaml_pp_pat(table, env_, pv))
      } else {
        pr_binding(bl.rev()) +
        @lib.str(" = match ") +
        @lib.str(ocaml_list_hd(bl)) +
        @lib.str(" with") +
        fnl() +
        @lib.v(0, ocaml_pp_pat(table, env_, pv))
      }
    _ =>
      pr_binding(bl.rev()) +
      @lib.str(" =") +
      fnl() +
      @lib.str("  ") +
      @lib.hov(2, ocaml_pp_expr(table, false, env_, @list.List([]), t_))
  }
}

///|
/// [pp_fix table par env i (ids,bl) args]: names of the functions ([ids])
/// are already pushed in [env], and passed here just for convenience.
fn ocaml_pp_fix(
  table : State,
  par : Bool,
  env : Env,
  i : Int32,
  fix : (Array[String], Array[MlAst]),
  args : @list.List[@lib.Pp],
) -> @lib.Pp raise {
  let (ids, bl) = fix
  pp_par(
    par,
    @lib.v(
      0,
      @lib.str("let rec ") +
      bk_prvect_with_sep(
        () => fnl() + @lib.str("and "),
        (fiti : (String, MlAst)) => {
          let (fi, ti) = fiti
          @lib.str(fi) + ocaml_pp_function(table, env, ti)
        },
        ids.mapi((k, id) => (id, bl[k])),
      ) +
      fnl() +
      @lib.hov(2, @lib.str("in ") + pp_apply(@lib.str(ids[i]), false, args)),
    ),
  )
}

///|
/// [cut2 ()]: ad-hoc double-newline in v boxes, with enough negative
/// whitespace to avoid indenting the intermediate blank line.
fn ocaml_cut2() -> @lib.Pp {
  @lib.brk(0, -100000) + @lib.brk(0, 0)
}

///|
/// [pp_val table e typ]
fn ocaml_pp_val(table : State, e : @lib.Pp, typ : MlType) -> @lib.Pp raise {
  @lib.hov(
    4,
    @lib.str("(** val ") +
    e +
    @lib.str(" :") +
    @lib.spc() +
    ocaml_pp_type(table, false, @list.List([]), typ) +
    @lib.str(" **)"),
  ) +
  ocaml_cut2()
}

// Pretty-printing of [Dfix]

///|
/// [pp_callback r name]
fn ocaml_pp_callback(r : Global, name : @lib.Pp) -> @lib.Pp {
  let alias_ = @lib.str(find_callback(r)) catch {
    @clib.NotFound => return @lib.mt()
  }
  ocaml_cut2() +
  @lib.hov(
    0,
    @lib.str("let () = Stdlib.Callback.register \"") +
    alias_ +
    @lib.str("\" ") +
    name,
  )
}

///|
/// [pp_Dfix table (rv,c,t)]
fn ocaml_pp_Dfix(
  table : State,
  rv : Array[Global],
  c : Array[MlAst],
  t : Array[MlType],
) -> @lib.Pp raise {
  let names = rv.map(r => {
    if is_inline_custom(r) {
      @lib.mt()
    } else {
      ocaml_pp_global_name(table, Term, r)
    }
  })
  let is_void = (i : Int32) => {
    is_inline_custom(rv[i]) || (!is_custom(rv[i]) && c[i] is MLexn("UNUSED"))
  }
  fn pp(init : Bool, i : Int32) -> @lib.Pp raise {
    if i >= rv.length() {
      @lib.mt()
    } else if is_void(i) {
      pp(init, i + 1)
    } else {
      let def = if is_custom(rv[i]) {
        @lib.str(" = ") + @lib.str(find_custom(rv[i]))
      } else {
        ocaml_pp_function(table, empty_env(table), c[i])
      }
      // OCaml evaluates the operands of [++] right to left
      let rest = pp(false, i + 1)
      let pv = ocaml_pp_val(table, names[i], t[i])
      (if init { @lib.mt() } else { ocaml_cut2() }) +
      pv +
      @lib.str(if init { "let rec " } else { "and " }) +
      names[i] +
      def +
      rest
    }
  }

  let callbacks = rv
    .mapi((i, r) => {
      if is_void(i) {
        @lib.mt()
      } else {
        ocaml_pp_callback(r, names[i])
      }
    })
    .fold(init=@lib.mt(), (acc, p) => acc + p)
  pp(true, 0) + callbacks
}

// Pretty-printing of inductive types declaration.

///|
/// [pp_equiv table param_list name inst (equiv, i)]
fn ocaml_pp_equiv(
  table : State,
  param_list : @list.List[String],
  name : @lib.Pp,
  inst : InfvInst,
  e : (Equiv, Int32),
) -> @lib.Pp raise {
  match e {
    (NoEquiv, _) => @lib.mt()
    (Equiv(kn), i) => {
      let r = {
        glob: IndRef({ mind: @kernel.KerPair::make1(kn), idx: i, }),
        inst,
      }
      @lib.str(" = ") +
      ocaml_pp_parameters(param_list) +
      ocaml_pp_global(table, Type, r)
    }
    (RenEquiv(ren), _) =>
      @lib.str(" = ") +
      ocaml_pp_parameters(param_list) +
      @lib.str(ren + ".") +
      name
  }
}

///|
/// [pp_one_ind table prefix inst ip_equiv pl name cnames ctyps]
fn ocaml_pp_one_ind(
  table : State,
  prefix : String,
  inst : InfvInst,
  ip_equiv : (Equiv, Int32),
  pl : @list.List[String],
  name : @lib.Pp,
  cnames : Array[@lib.Pp],
  ctyps : Array[@list.List[MlType]],
) -> @lib.Pp raise {
  let pl = rename_tvars(ocaml_keywords, pl)
  let pp_constructor = (i : Int32, typs : @list.List[MlType]) => {
    (if i == 0 { @lib.mt() } else { fnl() }) +
    @lib.hov(
      3,
      @lib.str("| ") +
      cnames[i] +
      (if typs.is_empty() { @lib.mt() } else { @lib.str(" of ") }) +
      bk_prlist_with_sep(
        () => @lib.spc() + @lib.str("* "),
        t => ocaml_pp_type(table, true, pl, t),
        typs,
      ),
    )
  }
  // OCaml evaluates the operands of [++] right to left
  let pcons = if ctyps.length() == 0 {
    @lib.str(" |")
  } else {
    fnl() + @lib.v(0, bk_prvecti(pp_constructor, ctyps))
  }
  let peq = ocaml_pp_equiv(table, pl, name, inst, ip_equiv)
  ocaml_pp_parameters(pl) +
  @lib.str(prefix) +
  name +
  peq +
  @lib.str(" =") +
  pcons
}

///|
/// [pp_logical_ind packet]
fn ocaml_pp_logical_ind(packet : MlIndPacket) -> @lib.Pp {
  ocaml_pp_comment(
    @lib.str(packet.ip_typename) + @lib.str(" : logical inductive"),
  ) +
  fnl() +
  ocaml_pp_comment(
    @lib.str("with constructors : ") +
    @lib.prvect_with_sep(@lib.spc, @lib.str, packet.ip_consnames),
  ) +
  fnl()
}

///|
/// [pp_singleton table packet]
fn ocaml_pp_singleton(table : State, packet : MlIndPacket) -> @lib.Pp raise {
  let name = ocaml_pp_global_name(table, Type, packet.ip_typename_ref)
  let l = rename_tvars(ocaml_keywords, packet.ip_vars)
  @lib.hov(
    2,
    @lib.str("type ") +
    ocaml_pp_parameters(l) +
    name +
    @lib.str(" =") +
    @lib.spc() +
    ocaml_pp_type(table, false, l, ocaml_list_hd(packet.ip_types[0])) +
    fnl() +
    ocaml_pp_comment(
      @lib.str("singleton inductive, whose constructor was ") +
      @lib.str(packet.ip_consnames[0]),
    ),
  )
}

///|
/// [pp_record table fields ip_equiv packet]
fn ocaml_pp_record(
  table : State,
  fields : @list.List[Global?],
  ip_equiv : (Equiv, Int32),
  packet : MlIndPacket,
) -> @lib.Pp raise {
  let ind = packet.ip_typename_ref
  let name = ocaml_pp_global_name(table, Type, ind)
  let fieldnames = ocaml_pp_fields(table, ind, fields)
  let l = ocaml_list_combine(fieldnames, packet.ip_types[0])
  let pl = rename_tvars(ocaml_keywords, packet.ip_vars)
  // OCaml evaluates the operands of [++] right to left
  let pfields = bk_prlist_with_sep(
    () => @lib.str(";") + @lib.spc(),
    (pt : (@lib.Pp, MlType)) => {
      pt.0 + @lib.str(" : ") + ocaml_pp_type(table, true, pl, pt.1)
    },
    l,
  )
  let peq = ocaml_pp_equiv(table, pl, name, ind.inst, ip_equiv)
  @lib.str("type ") +
  ocaml_pp_parameters(pl) +
  name +
  peq +
  @lib.str(" = { ") +
  @lib.hov(0, pfields) +
  @lib.str(" }")
}

///|
/// [pp_coind pl name]
fn ocaml_pp_coind(pl : @list.List[String], name : @lib.Pp) -> @lib.Pp raise {
  let pl = rename_tvars(ocaml_keywords, pl)
  ocaml_pp_parameters(pl) +
  name +
  @lib.str(" = ") +
  ocaml_pp_parameters(pl) +
  @lib.str("__") +
  name +
  @lib.str(" Lazy.t") +
  fnl() +
  @lib.str("and ")
}

///|
/// [pp_ind table co ind]
fn ocaml_pp_ind(table : State, co : Bool, ind : MlInd) -> @lib.Pp raise {
  let prefix = if co { "__" } else { "" }
  let initkwd = @lib.str("type ")
  let nextkwd = fnl() + @lib.str("and ")
  let names = ind.ind_packets.map(p => {
    if p.ip_logical {
      @lib.mt()
    } else {
      ocaml_pp_global_name(table, Type, p.ip_typename_ref)
    }
  })
  let cnames = ind.ind_packets.map(p => {
    if p.ip_logical {
      []
    } else {
      p.ip_types.mapi((j, _) => {
        ocaml_pp_global(table, Cons, p.ip_consnames_ref[j])
      })
    }
  })
  fn pp(i : Int32, kwd : @lib.Pp) -> @lib.Pp raise {
    if i >= ind.ind_packets.length() {
      @lib.mt()
    } else {
      let ip = ind.ind_packets[i].ip_typename_ref
      let ip_equiv = (ind.ind_equiv, i)
      let p = ind.ind_packets[i]
      if is_custom(ip) {
        pp(i + 1, kwd)
      } else if p.ip_logical {
        // OCaml evaluates the operands of [++] right to left
        let rest = pp(i + 1, kwd)
        ocaml_pp_logical_ind(p) + rest
      } else {
        let inst = p.ip_typename_ref.inst
        // OCaml evaluates the operands of [++] right to left
        let rest = pp(i + 1, nextkwd)
        let pone = ocaml_pp_one_ind(
          table,
          prefix,
          inst,
          ip_equiv,
          p.ip_vars,
          names[i],
          cnames[i],
          p.ip_types,
        )
        kwd +
        (if co { ocaml_pp_coind(p.ip_vars, names[i]) } else { @lib.mt() }) +
        pone +
        rest
      }
    }
  }

  pp(0, initkwd)
}

// Pretty-printing of a declaration.

///|
/// [pp_mind table i]
fn ocaml_pp_mind(table : State, i : MlInd) -> @lib.Pp raise {
  match i.ind_kind {
    Singleton => ocaml_pp_singleton(table, i.ind_packets[0])
    Coinductive => ocaml_pp_ind(table, true, i)
    Record(fields) =>
      ocaml_pp_record(table, fields, (i.ind_equiv, 0), i.ind_packets[0])
    Standard => ocaml_pp_ind(table, false, i)
  }
}

///|
/// [pp_decl table d]
fn ocaml_pp_decl(table : State, d : MlDecl) -> @lib.Pp raise {
  match d {
    Dtype(r, _, _) if is_inline_custom(r) => @lib.mt()
    Dterm(r, _, _) if is_inline_custom(r) => @lib.mt()
    Dind(i) => ocaml_pp_mind(table, i)
    Dtype(r, l, t) => {
      let name = ocaml_pp_global_name(table, Type, r)
      let l = rename_tvars(ocaml_keywords, l)
      let (ids, def) = match (Some(find_type_custom(r)) catch { _ => None }) {
        Some((ids, s)) =>
          (
            ocaml_pp_string_parameters(ids),
            @lib.str(" =") + @lib.spc() + @lib.str(s),
          )
        None => {
          // OCaml evaluates the components of the pair right to left
          let def = if t is Taxiom {
            @lib.str(" (* AXIOM TO BE REALIZED *)")
          } else {
            @lib.str(" =") + @lib.spc() + ocaml_pp_type(table, false, l, t)
          }
          (ocaml_pp_parameters(l), def)
        }
      }
      @lib.hov(2, @lib.str("type ") + ids + name + def)
    }
    Dterm(r, a, t) => {
      let def = if is_foreign_custom(r) {
        // If it it is an foreign custom, set the def to
        // ': type =  <quote>foreign_fun_name<quote> '.
        // TODO: I'm not sure, but could we use pp_native_string for quoting
        // the custom name of r?
        // OCaml evaluates the operands of [++] right to left
        let s = find_custom(r)
        @lib.str(": ") +
        ocaml_pp_type(table, false, @list.List([]), t) +
        @lib.str(" = \"") +
        @lib.str(s) +
        @lib.str("\"")
      } else if is_custom(r) {
        // Otherwise, check if it is a regular custom term.
        @lib.str(" = " + find_custom(r))
      } else {
        ocaml_pp_function(table, empty_env(table), a)
      }
      let name = ocaml_pp_global_name(table, Term, r)
      // If it is an foreign custom, begin the expression with
      // 'external'/'foreign' instead of 'let'
      let expr_begin = if is_foreign_custom(r) {
        @lib.str("external ")
      } else {
        @lib.str("let ")
      }
      // OCaml evaluates the operands of [++] right to left
      let pcb = ocaml_pp_callback(r, name)
      ocaml_pp_val(table, name, t) +
      @lib.hov(0, expr_begin + name + def + @lib.mt()) +
      pcb
    }
    Dfix(rv, defs, typs) => ocaml_pp_Dfix(table, rv, defs, typs)
  }
}

///|
/// [pp_spec table s]
fn ocaml_pp_spec(table : State, s : MlSpec) -> @lib.Pp raise {
  match s {
    Sval(r, _) if is_inline_custom(r) => @lib.mt()
    Stype(r, _, _) if is_inline_custom(r) => @lib.mt()
    Sind(i) => ocaml_pp_mind(table, i)
    Sval(r, t) => {
      let def = ocaml_pp_type(table, false, @list.List([]), t)
      let name = ocaml_pp_global_name(table, Term, r)
      @lib.hov(2, @lib.str("val ") + name + @lib.str(" :") + @lib.spc() + def)
    }
    Stype(r, vl, ot) => {
      let name = ocaml_pp_global_name(table, Type, r)
      let l = rename_tvars(ocaml_keywords, vl)
      let (ids, def) = match (Some(find_type_custom(r)) catch { _ => None }) {
        Some((ids, s)) =>
          (
            ocaml_pp_string_parameters(ids),
            @lib.str(" =") + @lib.spc() + @lib.str(s),
          )
        None => {
          let ids = ocaml_pp_parameters(l)
          match ot {
            None => (ids, @lib.mt())
            Some(Taxiom) => (ids, @lib.str(" (* AXIOM TO BE REALIZED *)"))
            Some(t) =>
              (
                ids,
                @lib.str(" =") + @lib.spc() + ocaml_pp_type(table, false, l, t),
              )
          }
        }
      }
      @lib.hov(2, @lib.str("type ") + ids + name + def)
    }
  }
}

///|
/// [pp_specif table (l,s)]
fn ocaml_pp_specif(table : State, x : (String, MlSpecif)) -> @lib.Pp raise {
  match x {
    (_, Spec(Sval(_) as s)) => ocaml_pp_spec(table, s)
    (l, Spec(s)) =>
      match table.get_duplicate(table.get_top_visible_mp(), l) {
        None => ocaml_pp_spec(table, s)
        Some(ren) =>
          @lib.hov(
            1,
            @lib.str("module " + ren + " : sig") +
            fnl() +
            ocaml_pp_spec(table, s),
          ) +
          fnl() +
          @lib.str("end") +
          fnl() +
          @lib.str("include module type of struct include " + ren + " end")
      }
    (l, Smodule(mt)) => {
      let def = ocaml_pp_module_type(table, @list.List([]), mt)
      let name = ocaml_pp_modname(table, MPdot(table.get_top_visible_mp(), l))
      @lib.hov(1, @lib.str("module ") + name + @lib.str(" :") + fnl() + def) +
      (match table.get_duplicate(table.get_top_visible_mp(), l) {
        None => @lib.mt()
        Some(ren) =>
          fnl() +
          @lib.hov(
            1,
            @lib.str("module " + ren + " :") +
            @lib.spc() +
            @lib.str("module type of struct include ") +
            name +
            @lib.str(" end"),
          )
      })
    }
    (l, Smodtype(mt)) => {
      let def = ocaml_pp_module_type(table, @list.List([]), mt)
      let name = ocaml_pp_modname(table, MPdot(table.get_top_visible_mp(), l))
      @lib.hov(
        1,
        @lib.str("module type ") + name + @lib.str(" =") + fnl() + def,
      ) +
      (match table.get_duplicate(table.get_top_visible_mp(), l) {
        None => @lib.mt()
        Some(ren) => fnl() + @lib.str("module type " + ren + " = ") + name
      })
    }
  }
}

///|
/// [pp_module_type table params mt]
fn ocaml_pp_module_type(
  table : State,
  params : @list.List[@kernel.MBId],
  mt : MlModuleType,
) -> @lib.Pp raise {
  match mt {
    MTident(kn) => ocaml_pp_modname(table, kn)
    MTfunsig(mbid, mt, mt_) => {
      let typ = ocaml_pp_module_type(table, @list.List([]), mt)
      let name = ocaml_pp_modname(table, MPbound(mbid))
      let def = ocaml_pp_module_type(table, params.prepend(mbid), mt_)
      @lib.str("functor (") +
      name +
      @lib.str(":") +
      typ +
      @lib.str(") ->") +
      fnl() +
      def
    }
    MTsig(mp, sign) => {
      let l = table.with_visibility(mp, params, table => {
        let try_pp_specif = (l : @list.List[@lib.Pp], x : (String, MlSpecif)) => {
          let px = ocaml_pp_specif(table, x)
          if @lib.ismt(px) {
            l
          } else {
            l.prepend(px)
          }
        }
        // We cannot use fold_right here due to side effects in pp_specif
        let l = sign.fold(init=@list.List([]), try_pp_specif)
        l.rev()
      })
      @lib.str("sig") +
      fnl() +
      (if l.is_empty() {
        @lib.mt()
      } else {
        @lib.v(1, @lib.str(" ") + @lib.prlist_with_sep(ocaml_cut2, x => x, l)) +
        fnl()
      }) +
      @lib.str("end")
    }
    MTwith(mt, ML_With_type(rlv, idl, vl, typ)) => {
      let ids = ocaml_pp_parameters(rename_tvars(ocaml_keywords, vl))
      let mp_mt = msid_of_mt(mt)
      let (l, idl_) = modu_list_sep_last(idl)
      let mp_w = idl_.fold(init=mp_mt, (mp, l) => MPdot(mp, l))
      let r = { glob: ConstRef(@kernel.KerPair::make2(mp_w, l)), inst: rlv, }
      let pp_w = table.with_visibility(mp_mt, @list.List([]), table => {
        @lib.str(" with type ") + ids + ocaml_pp_global(table, Type, r)
      })
      // OCaml evaluates the operands of [++] right to left
      let ptyp = ocaml_pp_type(table, false, vl, typ)
      ocaml_pp_module_type(table, @list.List([]), mt) +
      pp_w +
      @lib.str(" = ") +
      ptyp
    }
    MTwith(mt, ML_With_module(idl, mp)) => {
      let mp_mt = msid_of_mt(mt)
      let mp_w = idl.fold(init=mp_mt, (mp, id) => MPdot(mp, id))
      let pp_w = table.with_visibility(mp_mt, @list.List([]), table => {
        @lib.str(" with module ") + ocaml_pp_modname(table, mp_w)
      })
      // OCaml evaluates the operands of [++] right to left
      let pmp = ocaml_pp_modname(table, mp)
      ocaml_pp_module_type(table, @list.List([]), mt) +
      pp_w +
      @lib.str(" = ") +
      pmp
    }
  }
}

///|
/// [is_short]
fn ocaml_is_short(me : MlModuleExpr) -> Bool {
  me is (MEident(_) | MEapply(_))
}

///|
/// [pp_structure_elem table (l,e)]
fn ocaml_pp_structure_elem(
  table : State,
  x : (String, MlStructureElem),
) -> @lib.Pp raise {
  match x {
    (l, SEdecl(d)) =>
      match table.get_duplicate(table.get_top_visible_mp(), l) {
        None => ocaml_pp_decl(table, d)
        Some(ren) =>
          @lib.v(
            1,
            @lib.str("module " + ren + " = struct") +
            fnl() +
            ocaml_pp_decl(table, d),
          ) +
          fnl() +
          @lib.str("end") +
          fnl() +
          @lib.str("include " + ren)
      }
    (l, SEmodule(m)) => {
      let typ = if table.get_phase() is Pre {
        // virtual printing of the type, in order to have a correct mli later
        @lib.str(": ") +
        ocaml_pp_module_type(table, @list.List([]), m.ml_mod_type)
      } else {
        @lib.mt()
      }
      let def = ocaml_pp_module_expr(table, @list.List([]), m.ml_mod_expr)
      let name = ocaml_pp_modname(table, MPdot(table.get_top_visible_mp(), l))
      @lib.hov(
        1,
        @lib.str("module ") +
        name +
        typ +
        @lib.str(" =") +
        (if ocaml_is_short(m.ml_mod_expr) { @lib.spc() } else { fnl() }) +
        def,
      ) +
      (match table.get_duplicate(table.get_top_visible_mp(), l) {
        Some(ren) => fnl() + @lib.str("module " + ren + " = ") + name
        None => @lib.mt()
      })
    }
    (l, SEmodtype(m)) => {
      let def = ocaml_pp_module_type(table, @list.List([]), m)
      let name = ocaml_pp_modname(table, MPdot(table.get_top_visible_mp(), l))
      @lib.hov(
        1,
        @lib.str("module type ") + name + @lib.str(" =") + fnl() + def,
      ) +
      (match table.get_duplicate(table.get_top_visible_mp(), l) {
        None => @lib.mt()
        Some(ren) => fnl() + @lib.str("module type " + ren + " = ") + name
      })
    }
  }
}

///|
/// [pp_module_expr table params me]
fn ocaml_pp_module_expr(
  table : State,
  params : @list.List[@kernel.MBId],
  me : MlModuleExpr,
) -> @lib.Pp raise {
  match me {
    MEident(mp) => ocaml_pp_modname(table, mp)
    MEapply(me, me_) => {
      // OCaml evaluates the operands of [++] right to left
      let p_ = ocaml_pp_module_expr(table, @list.List([]), me_)
      ocaml_pp_module_expr(table, @list.List([]), me) +
      @lib.str("(") +
      p_ +
      @lib.str(")")
    }
    MEfunctor(mbid, mt, me) => {
      let name = ocaml_pp_modname(table, MPbound(mbid))
      let typ = ocaml_pp_module_type(table, @list.List([]), mt)
      let def = ocaml_pp_module_expr(table, params.prepend(mbid), me)
      @lib.str("functor (") +
      name +
      @lib.str(":") +
      typ +
      @lib.str(") ->") +
      fnl() +
      def
    }
    MEstruct(mp, sel) => {
      let l = table.with_visibility(mp, params, table => {
        let try_pp_structure_elem = (
          l : @list.List[@lib.Pp],
          x : (String, MlStructureElem),
        ) => {
          let px = ocaml_pp_structure_elem(table, x)
          if @lib.ismt(px) {
            l
          } else {
            l.prepend(px)
          }
        }
        // We cannot use fold_right here due to side effects in pp_structure_elem
        let l = sel.fold(init=@list.List([]), try_pp_structure_elem)
        l.rev()
      })
      @lib.str("struct") +
      fnl() +
      (if l.is_empty() {
        @lib.mt()
      } else {
        @lib.v(1, @lib.str(" ") + @lib.prlist_with_sep(ocaml_cut2, x => x, l)) +
        fnl()
      }) +
      @lib.str("end")
    }
  }
}

///|
/// [prlist_sep_nonempty sep f l]
fn[A] ocaml_prlist_sep_nonempty(
  sep : () -> @lib.Pp,
  f : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  match l {
    Empty => @lib.mt()
    More(h, tail=Empty) => f(h)
    More(h, tail=t) => {
      let e = f(h)
      let r = ocaml_prlist_sep_nonempty(sep, f, t)
      if @lib.ismt(e) {
        r
      } else {
        e + sep() + r
      }
    }
  }
}

///|
/// The [eval] of [do_struct] (monolithic extraction).
fn[A] ocaml_do_struct_eval(
  table : State,
  f : (State, A) -> @lib.Pp raise?,
  s : @list.List[(@kernel.ModPath, @list.List[A])],
) -> @list.List[@lib.Pp] raise? {
  match s {
    Empty => @list.List([])
    More((mp, sel), tail=l) =>
      table.with_visibility(mp, @list.List([]), table => {
        let h = ocaml_prlist_sep_nonempty(ocaml_cut2, s => f(table, s), sel)
        ocaml_do_struct_eval(table, f, l).prepend(h)
      })
  }
}

///|
/// [do_struct table f s]
fn[A] ocaml_do_struct(
  table : State,
  f : (State, A) -> @lib.Pp raise?,
  s : @list.List[(@kernel.ModPath, @list.List[A])],
) -> @lib.Pp raise? {
  let modular = table.get_modular()
  let p = if modular {
    // for monolithic extraction, we try to simulate the unavailability of
    // [MPfile] in names by artificially nesting these [MPfile]
    let ppl = (x : (@kernel.ModPath, @list.List[A])) => {
      let (mp, sel) = x
      table.with_visibility(mp, @list.List([]), table => {
        ocaml_prlist_sep_nonempty(ocaml_cut2, s => f(table, s), sel)
      })
    }
    s.map(ppl)
  } else {
    ocaml_do_struct_eval(table, f, s)
  }
  let p = ocaml_prlist_sep_nonempty(ocaml_cut2, x => x, p)
  @lib.v(0, p) + fnl()
}

///|
/// [pp_struct table s]
fn ocaml_pp_struct(table : State, s : MlStructure) -> @lib.Pp raise {
  ocaml_do_struct(table, (table, e) => ocaml_pp_structure_elem(table, e), s)
}

///|
/// [pp_signature table s]
fn ocaml_pp_signature(table : State, s : MlSignature) -> @lib.Pp raise {
  ocaml_do_struct(table, (table, e) => ocaml_pp_specif(table, e), s)
}

///|
/// [file_naming state mp]
fn ocaml_file_naming(state : State, mp : @kernel.DirPath) -> String {
  file_of_modfile(state.get_table(), mp)
}

///|
/// [ocaml_descr]
pub let ocaml_descr : LanguageDescr[State] = {
  keywords: ocaml_keywords,
  file_suffix: ".ml",
  file_naming: (s, mp) => ocaml_file_naming(s, mp),
  preamble: (t, n, c, u, usf) => ocaml_preamble(t, n, c, u, usf),
  pp_struct: (t, s) => ocaml_pp_struct(t, s),
  sig_suffix: Some(".mli"),
  sig_preamble: (t, n, c, u, usf) => ocaml_sig_preamble(t, n, c, u, usf),
  pp_sig: (t, s) => ocaml_pp_signature(t, s),
  pp_decl: (t, d) => ocaml_pp_decl(t, d),
  unquote: s => s,
  upper_types: false,
  char_type: Some("char"),
  string_type: Some("string"),
  modular: true,
  id_of_filename: _ => "Main",
}
