// Port of gramlib/gramext.ml: positions and associativities of grammar
// levels.

///|
/// Where to insert a fresh level (`Gramext.position`).
#derive(Eq, Debug)
pub(all) enum Position {
  First
  Last
  Before(String)
  After(String)
}

///|
/// Level associativity (`Gramext.g_assoc`).
#derive(Eq, Debug)
pub(all) enum GAssoc {
  NonA
  RightA
  LeftA
  BothA
}

///|
/// `Gramext.pr_assoc` (returns a string instead of a `Pp.t`).
pub fn GAssoc::pr(self : GAssoc) -> String {
  match self {
    BothA => "multi associativity"
    LeftA => "left associativity"
    RightA => "right associativity"
    NonA => "no associativity"
  }
}

///|
/// Returns whether SELF means SELF, respectively on the left and on the right.
fn GAssoc::split(self : GAssoc) -> (Bool, Bool) {
  match self {
    BothA => (true, true)
    LeftA => (true, false)
    RightA => (false, true)
    NonA => (false, false)
  }
}

///|
/// Whether SELF means SELF on the left.
pub fn GAssoc::self_on_the_left(self : GAssoc) -> Bool {
  self.split().0
}

///|
/// Whether SELF means SELF on the right.
pub fn GAssoc::self_on_the_right(self : GAssoc) -> Bool {
  self.split().1
}

///|
/// `Gramext.g_assoc_eq`.
pub fn g_assoc_eq(a1 : GAssoc, a2 : GAssoc) -> Bool {
  a1 == a2
}
