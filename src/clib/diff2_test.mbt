// Tests of the Myers diff (port of clib/diff2.ml).

///|
fn d2_string_diff() -> @clib.Diff2[Array[String], String] {
  @clib.Diff2::make({ get: (t, i) => t[i], length: t => t.length(), })
}

///|
fn d2_show(e : @clib.Diff2Edit[String]) -> String {
  match e {
    Removed(p, s) => "-\{p}:\{s}"
    Added(p, s) => "+\{p}:\{s}"
    Common(p1, p2, s) => "=\{p1},\{p2}:\{s}"
  }
}

///|
test "diff2: lcs" {
  let d = d2_string_diff()
  let l = d.lcs(["a", "b", "c", "a", "b", "b", "a"], [
    "c", "b", "a", "b", "a", "c",
  ])
  inspect(
    l.to_array().map(x => "\{x.0},\{x.1}:\{x.2}").join(" "),
    content=(
      #|2,0:c 3,2:a 4,3:b 6,4:a
    ),
  )
  inspect(
    d.lcs([], []).length(),
    content=(
      #|0
    ),
  )
}

///|
test "diff2: diff, fold_left and iter" {
  let d = d2_string_diff()
  let a = ["a", "b", "c"]
  let b = ["a", "x", "c", "d"]
  // [diff] returns the edits last-first, as upstream
  inspect(
    d.diff(a, b).to_array().map(d2_show).join(" "),
    content=(
      #|+3:d =2,2:c +1:x -1:b =0,0:a
    ),
  )
  let n = d.fold_left(f=(n, _) => n + 1, init=0, a, b)
  inspect(
    n,
    content=(
      #|5
    ),
  )
  let out = []
  d.iter(f=e => out.push(d2_show(e)), a, b)
  inspect(
    out.join(" "),
    content=(
      #|=0,0:a -1:b +1:x =2,2:c +3:d
    ),
  )
  // a custom equality
  let ci = d.diff(equal=(x, y) => x.to_upper() == y.to_upper(), ["A", "b"], [
    "a", "B",
  ])
  inspect(
    ci.to_array().map(d2_show).join(" "),
    content=(
      #|=1,1:b =0,0:A
    ),
  )
}
