// White-box tests of fixes from the faithfulness review of src/vernac
// (private helpers: Format's [%.3G], [CList.duplicates], the locations of
// [parse_format], fuzzy search, errors re-raised with their location,
// catchable [Invalid_argument]/[Not_found], exception printers).

///|
test "review: %.3G rounds the exact value, ties to even" {
  let cases : Array[Double] = [
    1005.0, 1025.0, 1225.0, 1015.0, 10050000.0, 999.5, 123.0, 1234.5, 0.5, 0.00012345,
    0.0001, 100000.0, 1.0e-307, 5.0e-324, -0.0, 0.0, -1234.0, 99.95, 1.0e300,
  ]
  inspect(
    cases.map(vctl_sprintf_g3).join(" "),
    content=(
      #|1E+03 1.02E+03 1.22E+03 1.02E+03 1E+07 1E+03 123 1.23E+03 0.5 0.000123 0.0001 1E+05 1E-307 4.94E-324 -0 0 -1.23E+03 100 1E+300
    ),
  )
}

///|
test "review: CList.duplicates order" {
  let l = @list.List(["x", "y", "x", "x", "y"])
  inspect(
    msyn_duplicates((a, b) => a == b, l).to_array().join(" "),
    content="y x",
  )
  inspect(
    msyn_first_duplicate((a, b) => a == b, l).unwrap_or("none"),
    content="y",
  )
  inspect(
    msyn_first_duplicate((a, b) => a == b, @list.List(["a", "b", "c"])).unwrap_or(
      "none",
    ),
    content="none",
  )
  inspect(
    msyn_duplicates((a, b) => a == b, @list.List(["a", "b", "a", "b"]))
    .to_array()
    .join(" "),
    content="a b",
  )
}

///|
test "review: parse_format locations end on the last byte of a token" {
  // the string token ["∀∀ '∀∀'"] at bytes 10-27 (15 bytes, quotes
  // included); OCaml: [make_loc 0 5] and [make_loc 8 13]
  let loc = @lib.Loc::make_loc(10, 27)
  let toks = msyn_parse_format(@lib.CAst::make("∀∀ '∀∀'", loc~))
  inspect(
    toks
    .to_array()
    .map(t => {
      match t.0 {
        Some(l) => "\{l.bp}-\{l.ep}"
        None => "-"
      }
    })
    .join(" "),
    content="11-17 19-25",
  )
}

///|
test "review: fuzzy search threshold counts bytes" {
  // "αβγ" is 6 bytes: fuzzy matching applies (edit distance 1 <= 2)
  inspect(
    search_string_contains_upto(pattern="αβγ", "xαβδx"),
    content="true",
  )
  // "abc" is 3 bytes: exact substring
  inspect(search_string_contains_upto(pattern="abc", "xabdx"), content="false")
}

///|
fn review_loc(l : @lib.Loc?) -> String {
  match l {
    Some(l) => "\{l.bp}-\{l.ep}"
    None => "none"
  }
}

///|
test "review: Indschemes keeps the location of an error under TacticFailure" {
  let loc = @lib.Loc::make_loc(3, 7)
  let e : Error = @engine.TacticFailure(
    @lib.LocatedError(loc, @library.NotFound),
  )
  inspect(review_loc(isch_exn_loc(e)), content="3-7")
  let e : Error = @lib.LocatedError(
    @lib.Loc::make_loc(1, 2),
    @engine.TacticFailure(@lib.UserError(Some(loc), @lib.str("x"))),
  )
  inspect(review_loc(isch_exn_loc(e)), content="1-2")
  inspect(review_loc(isch_exn_loc(@library.NotFound)), content="none")
}

///|
test "review: Library.error_in_intern keeps the location" {
  let dp = @kernel.DirPath::make(["ReviewLib"])
  let loc = @lib.Loc::make_loc(4, 9)
  let r : Unit = lib_error_in_intern(
    ("file", "x.vo"),
    dp,
    @lib.LocatedError(loc, @library.NotFound),
  ) catch {
    e => {
      inspect(review_loc(@lib.Loc::get_loc(e)), content="4-9")
      guard @lib.Loc::strip(e) is LibraryInternError(inner, _, _) else {
        fail("not an InternError")
      }
      // the error carried by [InternError] has no location wrapper
      inspect(review_loc(@lib.Loc::get_loc(inner)), content="none")
    }
  }
  ignore(r)
}

///|
test "review: exception printers print Failure as OCaml" {
  inspect(
    @lib.string_of_ppcmds(himsg_print_anomaly(false, Failure("a\"b"))),
    content=(
      #|Uncaught exception Failure("a\"b").
    ),
  )
}

///|
test "review: catchable index errors" {
  let a = ["x", "y"]
  inspect(aid_array_get(a, 1), content="y")
  let r = try aid_array_get(a, -1) catch {
    @clib.InvalidArgument(msg) => "Invalid_argument " + msg
    _ => "other"
  } noraise {
    _ => "no error"
  }
  inspect(r, content="Invalid_argument index out of bounds")
  let r = try ve_list_nth_opt(@list.List([1, 2]), -1) catch {
    @clib.InvalidArgument(msg) => "Invalid_argument " + msg
    _ => "other"
  } noraise {
    x => x.map(i => i.to_string()).unwrap_or("none")
  }
  inspect(r, content="Invalid_argument List.nth")
}

///|
test "review: Context.Named.instance skips local definitions" {
  let nat : @kernel.Constr = Rel(1)
  // newest first: z (assumption), y := x (definition), x (assumption)
  let ctx : @list.List[@kernel.NamedDecl] = @list.List([
    NLocalAssum("z", Relevant, nat),
    NLocalDef("y", Relevant, Var("x"), nat),
    NLocalAssum("x", Relevant, nat),
  ])
  inspect(
    crr_named_instance(ctx)
    .map(c => {
      match c {
        Var(id) => id
        _ => "?"
      }
    })
    .join(" "),
    content="x z",
  )
}
