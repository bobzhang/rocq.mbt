// Tests of ssrview.mbt: the view hint database (AdaptorDb).

///|
/// Start a compilation unit if none is started (tests share the process).
fn ssrv_test_lib() -> Unit raise {
  if @library.Lib::library_dp() == @kernel.DirPath::dummy() {
    let dp = @kernel.DirPath::make(["SsrviewTest"])
    @library.Lib::init()
    @library.Lib::start_compilation(dp, MPfile(dp))
    ignore(@library.Global::start_library(dp))
  }
}

///|
fn ssrv_test_names(l : @list.List[@pretyping.GlobConstr]) -> Array[String] {
  l
  .map(c => {
    match c.get() {
      GVar(id) => id
      _ => "?"
    }
  })
  .to_array()
}

///|
test "AdaptorDb: declare and get" {
  ssrv_test_lib()
  let v = (id : String) => @lib.DAst::make(@pretyping.GlobConstrR::GVar(id))
  debug_inspect(ssrv_test_names(@ssr.AdaptorDb::get(Forward)), content="[]")
  // the terms are added last first, each in front of the list
  @ssr.AdaptorDb::declare_(Forward, @list.List([v("ssrv_a"), v("ssrv_b")]))
  debug_inspect(
    ssrv_test_names(@ssr.AdaptorDb::get(Forward)),
    content=(
      #|["ssrv_a", "ssrv_b"]
    ),
  )
  // a hint already present (up to glob_constr_eq) is not added again
  @ssr.AdaptorDb::declare_(Forward, @list.List([v("ssrv_b"), v("ssrv_c")]))
  debug_inspect(
    ssrv_test_names(@ssr.AdaptorDb::get(Forward)),
    content=(
      #|["ssrv_c", "ssrv_a", "ssrv_b"]
    ),
  )
  // the kinds are separate tables
  debug_inspect(ssrv_test_names(@ssr.AdaptorDb::get(Backward)), content="[]")
  @ssr.AdaptorDb::declare_(Equivalence, @list.List([v("ssrv_e")]))
  debug_inspect(
    ssrv_test_names(@ssr.AdaptorDb::get(Equivalence)),
    content=(
      #|["ssrv_e"]
    ),
  )
  debug_inspect(ssrv_test_names(@ssr.AdaptorDb::get(Backward)), content="[]")
}

///|
test "AdaptorKind: VoCodec round trip" {
  for k in [@ssr.Forward, @ssr.Backward, @ssr.Equivalence] {
    let w = @clib.VoWriter::new()
    @clib.vo_encode(Some(k), w)
    let r = @clib.VoReader::new(w.contents())
    let k2 : @ssr.AdaptorKind? = @clib.vo_decode(r)
    assert_true(k2 == Some(k))
  }
}
