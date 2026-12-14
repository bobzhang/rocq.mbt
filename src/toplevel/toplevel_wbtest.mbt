// Unit tests of the compile path of the toplevel (os_hooks, aux_file,
// coqcargs, colors, ccompile).

///|
test "os_normalize_path" {
  assert_eq(os_normalize_path("/a/b/../c/./d"), "/a/c/d")
  assert_eq(os_normalize_path("/a//b/"), "/a/b")
  assert_eq(os_normalize_path("/.."), "/")
  // relative paths are made absolute against the current directory
  assert_eq(os_normalize_path("x/../y.vo"), os_normalize_path(os_getcwd() + "/y.vo"))
}

///|
test "os_source_of_vo: only .vo files have a source" {
  assert_eq(os_source_of_vo("/d/A.vo"), Some("/d/A.v"))
  assert_eq(os_source_of_vo("/d/A.v"), None)
  assert_eq(os_source_of_vo("/d/A.glob"), None)
  // no virtual .vos file, but a .vos file is compiled from its source
  assert_eq(os_source_of_vo("/d/A.vos"), None)
  assert_eq(os_source_of_library("/d/A.vos"), Some("/d/A.v"))
  assert_eq(os_source_of_library("/d/A.vo"), Some("/d/A.v"))
  assert_eq(os_source_of_library("/d/A.vok"), None)
}

///|
test "aux_remove_path_dot is CUnix.remove_path_dot" {
  assert_eq(aux_remove_path_dot("./"), ".")
  assert_eq(aux_remove_path_dot("././"), ".")
  assert_eq(aux_remove_path_dot(".//a/b"), "a/b")
  assert_eq(aux_remove_path_dot("./././a"), "a")
  assert_eq(aux_remove_path_dot("."), ".")
  assert_eq(aux_remove_path_dot("a/./b"), "a/./b")
}

///|
test "aux_escaped is OCaml's String.escaped" {
  assert_eq(aux_escaped("a\"b\\c\nd\te\rf"), "a\\\"b\\\\c\\nd\\te\\rf")
  // non-ASCII characters: the decimal escapes of their UTF-8 bytes
  assert_eq(aux_escaped("\u{e9}\u{01}"), "\\195\\169\\001")
}

///|
test "aux_file_name_for" {
  assert_eq(aux_file_name_for("dir/sub/Foo.v"), "dir/sub/.Foo.aux")
  assert_eq(aux_file_name_for("Foo.v"), "./.Foo.aux")
}

///|
test "ccompile_fmt3 is %.3f" {
  assert_eq(ccompile_fmt3(0.0), "0.000")
  assert_eq(ccompile_fmt3(1.5), "1.500")
  assert_eq(ccompile_fmt3(12.3456), "12.346")
  assert_eq(ccompile_fmt3(0.0004), "0.000")
}

///|
test "coqcargs_parse" {
  let o = coqcargs_parse(
    @list.List(["-o", "out/A.vo", "-vos", "-noglob", "A.v", "-beautify"]),
  )
  assert_eq(o.compilation_mode, BuildVos)
  assert_eq(o.compile_file, Some("./A.v"))
  assert_eq(o.compilation_output_name, Some("out/A.vo"))
  assert_eq(o.glob_out, Some(NoGlob))
  assert_true(o.beautify)
  let o = coqcargs_parse(@list.List(["-dump-glob", "g.glob", "/abs/B.v"]))
  assert_eq(o.compilation_mode, BuildVo)
  assert_eq(o.compile_file, Some("/abs/B.v"))
  assert_eq(o.glob_out, Some(GlobFile("g.glob")))
}

///|
test "parse_extra_colors" {
  let (c, rest) = parse_extra_colors(
    emacs=false,
    @list.List(["x", "-color", "on", "y"]),
  )
  assert_eq(c, ColorOn)
  assert_eq(rest, @list.List(["x", "y"]))
  let (c, rest) = parse_extra_colors(emacs=false, @list.List(["z"]))
  assert_eq(c, ColorAuto)
  assert_eq(rest, @list.List(["z"]))
  // -emacs wins over -color
  let (c, _) = parse_extra_colors(emacs=true, @list.List(["-color", "on"]))
  assert_eq(c, ColorEmacs)
}

///|
test "coqtop_two_lines: input_line twice, End_of_file" {
  assert_eq(coqtop_two_lines("9.4+alpha\nabc\n"), Some(("9.4+alpha", "abc")))
  assert_eq(coqtop_two_lines("9.4+alpha\nabc"), Some(("9.4+alpha", "abc")))
  assert_eq(coqtop_two_lines("v\n\nmore"), Some(("v", "")))
  assert_eq(coqtop_two_lines("9.4+alpha\n"), None)
  assert_eq(coqtop_two_lines("9.4+alpha"), None)
  assert_eq(coqtop_two_lines("\n"), None)
  assert_eq(coqtop_two_lines(""), None)
}
