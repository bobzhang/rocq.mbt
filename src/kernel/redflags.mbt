// Port of kernel/redFlags.ml

///|
/// RedFlags.reds
#derive(Eq, Debug)
pub(all) struct Reds {
  flags : Int32
  ts : TransparentState
}

///|
/// RedFlags.red_kind
#derive(Eq, Debug)
pub(all) enum RedKind {
  FLAG(Int32)
  CONST(Constant)
  PROJ(ProjRepr)
  VAR(String)
}

///|
pub let fBETA : RedKind = FLAG(0b000001)

///|
pub let fDELTA : RedKind = FLAG(0b000010)

///|
pub let fMATCH : RedKind = FLAG(0b000100)

///|
pub let fFIX : RedKind = FLAG(0b001000)

///|
pub let fCOFIX : RedKind = FLAG(0b010000)

///|
pub let fZETA : RedKind = FLAG(0b100000)

///|
pub let no_red : Reds = { flags: 0, ts: transparent_state_empty, }

///|
pub fn Reds::add(self : Reds, k : RedKind) -> Reds {
  let ts = self.ts
  match k {
    FLAG(f) => { ..self, flags: self.flags | f, }
    CONST(kn) => { ..self, ts: { ..ts, tr_cst: ts.tr_cst.add(kn.canonical), }, }
    PROJ(p) => { ..self, ts: { ..ts, tr_prj: ts.tr_prj.add(p), }, }
    VAR(id) => { ..self, ts: { ..ts, tr_var: ts.tr_var.add(id), }, }
  }
}

///|
pub fn Reds::sub(self : Reds, k : RedKind) -> Reds {
  let ts = self.ts
  match k {
    FLAG(f) => { ..self, flags: self.flags & (0b111111 ^ f), }
    CONST(kn) =>
      { ..self, ts: { ..ts, tr_cst: ts.tr_cst.remove(kn.canonical), }, }
    PROJ(p) => { ..self, ts: { ..ts, tr_prj: ts.tr_prj.remove(p), }, }
    VAR(id) => { ..self, ts: { ..ts, tr_var: ts.tr_var.remove(id), }, }
  }
}

///|
pub fn Reds::add_list(self : Reds, l : Array[RedKind]) -> Reds {
  l.fold(init=self, (r, k) => r.add(k))
}

///|
pub fn Reds::sub_list(self : Reds, l : Array[RedKind]) -> Reds {
  l.fold(init=self, (r, k) => r.sub(k))
}

///|
pub fn Reds::transparent(self : Reds) -> TransparentState {
  self.ts
}

///|
pub fn Reds::add_transparent(self : Reds, ts : TransparentState) -> Reds {
  { ..self, ts, }
}

///|
pub fn mkflags(l : Array[RedKind]) -> Reds {
  no_red.add_list(l)
}

///|
pub fn mkfullflags(l : Array[RedKind]) -> Reds {
  { ..no_red, ts: transparent_state_full, }.add_list(l)
}

///|
/// RedFlags.red_set
pub fn Reds::set(self : Reds, k : RedKind) -> Bool {
  match k {
    FLAG(f) => (self.flags & f) != 0
    CONST(kn) => self.ts.is_transparent_constant(kn)
    PROJ(p) => self.ts.is_transparent_projection(p)
    VAR(id) => self.ts.is_transparent_variable(id)
  }
}

///|
pub fn Reds::red_projection(self : Reds, p : Projection) -> Bool {
  p.unfolded || self.set(PROJ(p.repr))
}

///|
pub let red_all : Reds = mkfullflags([
  fBETA, fDELTA, fZETA, fMATCH, fFIX, fCOFIX,
])

///|
pub let red_allnolet : Reds = mkfullflags([fBETA, fDELTA, fMATCH, fFIX, fCOFIX])

///|
pub let red_beta : Reds = mkflags([fBETA])

///|
pub let red_betadeltazeta : Reds = mkfullflags([fBETA, fDELTA, fZETA])

///|
pub let red_betaiota : Reds = mkflags([fBETA, fMATCH, fFIX, fCOFIX])

///|
pub let red_betaiotazeta : Reds = mkflags([fBETA, fMATCH, fFIX, fCOFIX, fZETA])

///|
pub let red_betazeta : Reds = mkflags([fBETA, fZETA])

///|
pub let red_delta : Reds = mkfullflags([fDELTA])

///|
pub let red_zeta : Reds = mkflags([fZETA])
