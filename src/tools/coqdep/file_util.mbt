// Port of tools/coqdep/lib/file_util.ml
//
// Deviations:
// - [Str.split_delim (Str.regexp "/+")] is written out ([split_delim_slashes];
//   Unix only, as the rest of the port).

///|
/// [Str.split_delim (Str.regexp "/+") s]: the pieces between maximal runs of
/// ['/'], keeping the empty pieces at both ends ([[]] for [""]).
fn split_delim_slashes(s : String) -> Array[String] {
  if s == "" {
    return []
  }
  let res = []
  let mut start = 0
  let mut i = 0
  while i < s.length() {
    if s[i] == '/' {
      res.push(str_sub(s, start, i - start))
      while i < s.length() && s[i] == '/' {
        i = i + 1
      }
      start = i
    } else {
      i = i + 1
    }
  }
  res.push(str_sub(s, start, s.length() - start))
  res
}

///|
/// [File_util.to_relative_path full_path]
fn to_relative_path(full_path : String) -> String {
  if @boot.Filename::is_relative(full_path) {
    return full_path
  }
  let cwd = split_delim_slashes(sys_getcwd())
  let path = split_delim_slashes(full_path)
  // remove_common_prefix
  let mut i = 0
  while i < cwd.length() && i < path.length() && cwd[i] == path[i] {
    i = i + 1
  }
  let rest_path = path[i:].to_array().join("/")
  let mut res = rest_path
  for _ in i..<cwd.length() {
    res = @boot.Filename::concat("..", res)
  }
  res
}

///|
/// [File_util.normalize_path path]
fn normalize_path(path : String) -> String {
  let path = split_delim_slashes(path)
  let acc : Array[String] = []
  for dir in path {
    match dir {
      "." => ()
      ".." =>
        if acc.is_empty() {
          acc.push("..")
        } else if acc[acc.length() - 1] == ".." {
          acc.push("..")
        } else {
          let _ = acc.pop()
        }
      dir => acc.push(dir)
    }
  }
  if acc.is_empty() {
    "."
  } else {
    acc.join("/")
  }
}

///|
/// [File_util.is_prefix a b]
fn is_prefix(a : String, b : String) -> Bool {
  let a = split_delim_slashes(a)
  let b = split_delim_slashes(b)
  if a.length() > b.length() {
    return false
  }
  for i in 0..<a.length() {
    if a[i] != b[i] {
      return false
    }
  }
  true
}
