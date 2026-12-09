// Universal value type used to erase the OCaml GADT typing of gramlib.
// See the header of `grammar.mbt` for the rationale.

///|
let univ_counter : Ref[Int32] = Ref(0)

///|
/// A value of some statically unknown type. Built with [Tag::inj] and
/// read back with [Tag::prj] (classic "universal type via references"
/// encoding, which needs neither `Any` nor unsafe casts).
pub struct Univ {
  priv id : Int32
  priv tag_name : String
  priv write : () -> Unit
}

///|
/// A typed injection/projection pair into [Univ]. Each call to
/// [Tag::new] creates a fresh, incompatible tag.
pub struct Tag[A] {
  priv id : Int32
  name : String
  priv cell : Ref[A?]
}

///|
pub fn[A] Tag::new(name : String) -> Tag[A] {
  univ_counter.val += 1
  { id: univ_counter.val, name, cell: Ref(None), }
}

///|
pub fn[A] Tag::inj(self : Tag[A], a : A) -> Univ {
  let cell = self.cell
  { id: self.id, tag_name: self.name, write: fn() { cell.val = Some(a) }, }
}

///|
pub fn[A] Tag::prj(self : Tag[A], u : Univ) -> A? {
  if u.id != self.id {
    return None
  }
  self.cell.val = None
  (u.write)()
  let r = self.cell.val
  self.cell.val = None
  r
}

///|
/// Inject into a dynamic [Obj].
pub fn[A] Tag::to_obj(self : Tag[A], a : A) -> Obj {
  Dyn(self.inj(a))
}

///|
/// Project out of a dynamic [Obj].
pub fn[A] Tag::of_obj(self : Tag[A], o : Obj) -> A? {
  match o {
    Dyn(u) => self.prj(u)
    _ => None
  }
}

///|
/// The dynamically-typed semantic values manipulated by the grammar engine.
///
/// * `Unit`, `Int`, `Str`, `Bool`: convenience scalars (`Str` is what most
///   token patterns return when matching).
/// * `List` / `Opt`: results of `LIST0`/`LIST1` and `OPT` symbols
///   (OCaml `'a list` / `'a option`).
/// * `Loc`: a location (actions receive one as their last argument).
/// * `Fun`: a curried, partially applied semantic action. The tree parser
///   threads these exactly like OCaml threads `'a -> 'r` closures.
/// * `Dyn`: arbitrary user payload, see [Tag].
pub(all) enum Obj {
  Unit
  Int(Int32)
  Str(String)
  Bool(Bool)
  Loc(Loc)
  List(Array[Obj])
  Opt(Obj?)
  Fun((Obj) -> Obj raise)
  Dyn(Univ)
}

///|
pub impl Show for Obj with fn output(self, logger) {
  match self {
    Unit => logger.write_string("()")
    Int(i) => logger.write_string(i.to_string())
    Str(s) => logger.write_string(s.escape())
    Bool(b) => logger.write_string(b.to_string())
    Loc(l) => logger.write_string("<loc \{l.bp}-\{l.ep}>")
    List(xs) => {
      logger.write_string("[")
      for i, x in xs {
        if i > 0 {
          logger.write_string("; ")
        }
        Show::output(x, logger)
      }
      logger.write_string("]")
    }
    Opt(None) => logger.write_string("None")
    Opt(Some(x)) => {
      logger.write_string("Some(")
      Show::output(x, logger)
      logger.write_string(")")
    }
    Fun(_) => logger.write_string("<fun>")
    Dyn(u) => logger.write_string("<\{u.tag_name}>")
  }
}

///|
/// Apply a curried action value. Raises [GramFailure] when applied to a
/// non-function (this would be an ill-typed grammar in OCaml).
pub fn Obj::apply(self : Obj, arg : Obj) -> Obj raise {
  match self {
    Fun(f) => f(arg)
    _ => raise GramFailure("Obj::apply: not a function: \{self}")
  }
}

///|
pub fn Obj::to_int(self : Obj) -> Int32 raise {
  match self {
    Int(i) => i
    _ => raise GramFailure("Obj::to_int: \{self}")
  }
}

///|
pub fn Obj::to_str(self : Obj) -> String raise {
  match self {
    Str(s) => s
    _ => raise GramFailure("Obj::to_str: \{self}")
  }
}

///|
pub fn Obj::to_list(self : Obj) -> Array[Obj] raise {
  match self {
    List(l) => l
    _ => raise GramFailure("Obj::to_list: \{self}")
  }
}

///|
pub fn Obj::to_opt(self : Obj) -> Obj? raise {
  match self {
    Opt(o) => o
    _ => raise GramFailure("Obj::to_opt: \{self}")
  }
}

///|
pub fn Obj::to_loc(self : Obj) -> Loc raise {
  match self {
    Loc(l) => l
    _ => raise GramFailure("Obj::to_loc: \{self}")
  }
}

///|
/// Turn an uncurried action `f(args, loc)` taking the `arity` rule
/// arguments in rule order into the curried form expected by the engine:
/// camlp5 actions receive their arguments in *reverse* order
/// (`an -> ... -> a1 -> Loc.t -> r`).
pub fn curry_action(arity : Int32, f : (Array[Obj], Loc) -> Obj raise) -> Obj {
  fn go(k : Int32, acc : @list.List[Obj]) -> Obj {
    if k == 0 {
      Fun(loc => f(acc.to_array(), loc.to_loc()))
    } else {
      Fun(a => go(k - 1, acc.prepend(a)))
    }
  }

  go(arity, @list.List([]))
}
