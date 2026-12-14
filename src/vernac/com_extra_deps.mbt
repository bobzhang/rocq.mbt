// Port of vernac/comExtraDeps.ml: the [From ... Extra Dependency] command.
//
// Deviations:
// - The summary "extra_deps" is an immutable sorted map from identifiers to
//   (physical path, location).
// - [query_extra_dep] raises [@library.NotFound] where OCaml's [Id.Map.find]
//   raises [Not_found].
// - The [Id.t option] argument is [id : String?].

///|
let xdeps_extra_deps : Ref[@sorted_map.SortedMap[String, (String, @lib.Loc?)]] = @library.Summary::ref_(
  name="extra_deps",
  stage=Synterp,
  @sorted_map.SortedMap::empty(),
)

///|
fn xdeps_bind_extra_dep(
  loc~ : @lib.Loc?,
  path : String,
  id : String,
) -> Unit raise @lib.UserError {
  match xdeps_extra_deps.val.get(id) {
    Some((other, loc)) =>
      @lib.user_err(
        @lib.str("Extra dependency ") +
        @lib.str(id) +
        @lib.str(" already bound to ") +
        @lib.str(other) +
        @lib.pr_opt((x : @lib.Loc) => @lib.str(" at ") + x.pr(), loc) +
        @lib.str("."),
      )
    None => xdeps_extra_deps.val = xdeps_extra_deps.val.insert(id, (path, loc))
  }
}

///|
/// [declare_extra_dep ?loc ~from ~file id]: locate [file] under the logical
/// path [from_] and, if [id] is given, bind it to the file.
pub fn declare_extra_dep(
  loc? : @lib.Loc,
  from_~ : @kernel.DirPath,
  file~ : String,
  id : String?,
) -> Unit raise {
  let file_path = find_extra_dep_with_logical_path(loc?, from_~, file~)
  match id {
    Some(id) => xdeps_bind_extra_dep(loc~, file_path, id)
    None => ()
  }
}

///|
/// The physical path bound to an extra dependency.
pub fn query_extra_dep(id : String) -> String raise @library.NotFound {
  match xdeps_extra_deps.val.get(id) {
    Some((path, _)) => path
    None => raise @library.NotFound
  }
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(xdeps_extra_deps)
}
