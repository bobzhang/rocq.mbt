// Kernel-side helpers needed by the second part of the engine port
// (termops, proofview, ...): small operations of the OCaml kernel API that
// the kernel itself did not need. Kept in a separate file so that the
// kernel port proper stays a faithful image of kernel/*.ml.

///|
fn debug_pr_puniverses(p : @lib.Pp, u : Instance) -> @lib.Pp {
  if u.is_empty() {
    p
  } else {
    p + @lib.str("(*") + @lib.str(u.to_string()) + @lib.str("*)")
  }
}

///|
fn debug_pr_ind(ind : Inductive) -> @lib.Pp {
  ind.mind.print() + @lib.str(",") + @lib.int(ind.idx)
}

///|
/// Constr.debug_print: raw printing of a term (no notations, no names
/// resolution). Projections print their inductive and argument number
/// (projection names are not stored in [ProjRepr]).
pub fn Constr::debug_print(c : Constr) -> @lib.Pp {
  match c {
    Rel(n) => @lib.str("#") + @lib.int(n)
    Meta(n) => @lib.str("Meta(") + @lib.int(n) + @lib.str(")")
    Var(id) => @lib.str(id)
    Sort(s) => s.debug_print()
    Cast(c, _, t) =>
      @lib.hov(
        1,
        @lib.str("(") +
        c.debug_print() +
        @lib.cut() +
        @lib.str(":") +
        t.debug_print() +
        @lib.str(")"),
      )
    Prod(na, t, c) =>
      @lib.hov(
        1,
        @lib.str("forall ") +
        @lib.str(na.name.to_string()) +
        @lib.str(" :") +
        @lib.spc() +
        t.debug_print() +
        @lib.str(",") +
        @lib.spc() +
        c.debug_print(),
      )
    Lambda(na, t, c) =>
      @lib.hov(
        1,
        @lib.str("fun ") +
        @lib.str(na.name.to_string()) +
        @lib.str(" :") +
        @lib.spc() +
        t.debug_print() +
        @lib.str(" =>") +
        @lib.spc() +
        c.debug_print(),
      )
    LetIn(na, b, t, c) =>
      @lib.hov(
        0,
        @lib.str("let ") +
        @lib.str(na.name.to_string()) +
        @lib.str(" :") +
        @lib.spc() +
        t.debug_print() +
        @lib.str(":=") +
        @lib.spc() +
        b.debug_print() +
        @lib.str(" in") +
        @lib.brk(1, 2) +
        c.debug_print(),
      )
    App(c, l) =>
      @lib.hov(
        1,
        @lib.str("(") +
        c.debug_print() +
        @lib.spc() +
        @lib.prvect_with_sep(@lib.spc, Constr::debug_print, l[:]) +
        @lib.str(")"),
      )
    Evar(e, l) => {
      let items : Array[@lib.Pp] = l
        .to_array()
        .map(o => {
          match o {
            None => @lib.str("?")
            Some(c) => c.debug_print()
          }
        })
      @lib.hov(
        1,
        @lib.str("Evar#") +
        @lib.int(e) +
        @lib.str("{") +
        @lib.prvect_with_sep(@lib.spc, x => x, items[:]) +
        @lib.str("}"),
      )
    }
    Const(c, u) =>
      @lib.str("Cst(") + debug_pr_puniverses(c.print(), u) + @lib.str(")")
    Ind(ind, u) =>
      @lib.str("Ind(") +
      debug_pr_puniverses(debug_pr_ind(ind), u) +
      @lib.str(")")
    Construct(cstr, u) =>
      @lib.str("Constr(") +
      debug_pr_puniverses(
        debug_pr_ind(cstr.ind) + @lib.str(",") + @lib.int(cstr.idx),
        u,
      ) +
      @lib.str(")")
    Proj(p, _, c) =>
      @lib.str("Proj(") +
      debug_pr_ind(p.repr.ind) +
      @lib.str("#") +
      @lib.int(p.repr.arg) +
      @lib.str(",") +
      c.debug_print() +
      @lib.str(")")
    Case(_, _, pms, p, iv, c, bl) => {
      let pr_ctx = (nas : Array[BinderAnnot], c : Constr) => {
        @lib.hov(
          2,
          @lib.hov(
            0,
            @lib.prvect(
              (na : BinderAnnot) => @lib.str(na.name.to_string()) + @lib.spc(),
              nas[:],
            ) +
            @lib.str("|-"),
          ) +
          @lib.spc() +
          c.debug_print(),
        )
      }
      let pr_invert = match iv {
        NoInvert => @lib.mt()
        CaseInvert(indices) =>
          @lib.spc() +
          @lib.str("Invert {indices=") +
          @lib.prvect_with_sep(@lib.spc, Constr::debug_print, indices[:]) +
          @lib.str("} ")
      }
      @lib.v(
        0,
        @lib.hv(
          0,
          @lib.str("Case") +
          @lib.brk(1, 1) +
          c.debug_print() +
          @lib.spc() +
          @lib.str("params") +
          @lib.brk(1, 1) +
          @lib.prvect((x : Constr) => @lib.spc() + x.debug_print(), pms[:]) +
          @lib.spc() +
          @lib.str("return") +
          @lib.brk(1, 1) +
          pr_ctx(p.names, p.body) +
          pr_invert +
          @lib.spc() +
          @lib.str("with"),
        ) +
        @lib.prvect(
          (b : CaseBranch) => @lib.spc() + pr_ctx(b.names, b.body),
          bl[:],
        ) +
        @lib.spc() +
        @lib.str("end"),
      )
    }
    Fix(f) => {
      let items : Array[@lib.Pp] = []
      for i, na in f.decl.names {
        items.push(
          @lib.str(na.name.to_string()) +
          @lib.str("/") +
          @lib.int(f.recindxs[i]) +
          @lib.str(":") +
          f.decl.types[i].debug_print() +
          @lib.cut() +
          @lib.str(":=") +
          f.decl.bodies[i].debug_print(),
        )
      }
      @lib.hov(
        1,
        @lib.str("fix ") +
        @lib.int(f.index) +
        @lib.spc() +
        @lib.str("{") +
        @lib.v(0, @lib.prvect_with_sep(@lib.spc, x => x, items[:])) +
        @lib.str("}"),
      )
    }
    CoFix(f) => {
      let items : Array[@lib.Pp] = []
      for i, na in f.decl.names {
        items.push(
          @lib.str(na.name.to_string()) +
          @lib.str(":") +
          f.decl.types[i].debug_print() +
          @lib.cut() +
          @lib.str(":=") +
          f.decl.bodies[i].debug_print(),
        )
      }
      @lib.hov(
        1,
        @lib.str("cofix ") +
        @lib.int(f.index) +
        @lib.spc() +
        @lib.str("{") +
        @lib.v(0, @lib.prvect_with_sep(@lib.spc, x => x, items[:])) +
        @lib.str("}"),
      )
    }
    Int(i) => @lib.str("Int(") + @lib.str(uint63_to_string(i)) + @lib.str(")")
    Float(f) =>
      @lib.str("Float(") + @lib.str(float64_to_string(f)) + @lib.str(")")
    String(s) =>
      @lib.str("String(") +
      @lib.str(debug_quote_bytes(pstring_to_string(s))) +
      @lib.str(")")
    Array(u, t, def, ty) =>
      @lib.str("Array(") +
      @lib.prvect_with_sep(@lib.pr_comma, Constr::debug_print, t[:]) +
      @lib.str(" | ") +
      def.debug_print() +
      @lib.str(" : ") +
      ty.debug_print() +
      @lib.str(")@{") +
      @lib.str(u.to_string()) +
      @lib.str("}")
  }
}

///|
/// OCaml's [Printf.sprintf "%S"] on a byte string (printable ASCII kept,
/// other bytes as decimal escapes).
fn debug_quote_bytes(b : Bytes) -> String {
  let buf = StringBuilder()
  buf.write_char('"')
  for byte in b {
    let c = byte.to_int()
    if c == '"'.to_int() || c == '\\'.to_int() {
      buf.write_char('\\')
      buf.write_char(Int32::unsafe_to_char(c))
    } else if c == '\n'.to_int() {
      buf.write_string("\\n")
    } else if c >= 32 && c < 127 {
      buf.write_char(Int32::unsafe_to_char(c))
    } else {
      let s = c.to_string()
      buf.write_char('\\')
      for _ in 0..<(3 - s.length()) {
        buf.write_char('0')
      }
      buf.write_string(s)
    }
  }
  buf.write_char('"')
  buf.to_string()
}
