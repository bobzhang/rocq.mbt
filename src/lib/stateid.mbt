// Port of lib/stateid.ml: state identifiers (the exception-info and
// document-validity parts are omitted).

///|
#derive(Eq, Compare, Hash, Debug)
pub struct Stateid {
  priv id : Int32
}

///|
pub let stateid_initial : Stateid = { id: 1, }

///|
pub let stateid_dummy : Stateid = { id: 0, }

///|
let stateid_cur : Ref[Int32] = Ref(1)

///|
pub fn Stateid::initial() -> Stateid {
  stateid_initial
}

///|
pub fn Stateid::dummy() -> Stateid {
  stateid_dummy
}

///|
/// A fresh state identifier.
pub fn Stateid::fresh() -> Stateid {
  stateid_cur.val += 1
  { id: stateid_cur.val, }
}

///|
pub fn Stateid::to_string(self : Stateid) -> String {
  self.id.to_string()
}

///|
pub fn Stateid::print(self : Stateid) -> Pp {
  int(self.id)
}

///|
pub fn Stateid::of_int(id : Int32) -> Stateid {
  { id, }
}

///|
pub fn Stateid::to_int(self : Stateid) -> Int32 {
  self.id
}

///|
pub fn Stateid::newer_than(self : Stateid, other : Stateid) -> Bool {
  self.id > other.id
}
