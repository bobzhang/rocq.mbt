// The [rocq] executable: the driver is the library src/rocqmain, so that
// other programs can link it with more statically linked plugins (see
// PORTING.md, Plugins).

///|
fn main {
  @rocqmain.run()
}
