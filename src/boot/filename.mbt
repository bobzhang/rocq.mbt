// Port of the parts of OCaml's Stdlib [Filename] module (Unix semantics)
// that boot/ and sysinit/ use. Not part of boot/ upstream: OCaml programs
// get it from the standard library.
//
// Deviations:
// - Only the Unix ([Sys.os_type = "Unix"]) implementation is ported.
// - OCaml strings are bytes; these functions index UTF-16 code units, which
//   gives the same results since they only look for the ASCII characters
//   '/' and '.'.
// - [Filename.chop_extension] raises [@clib.InvalidArgument] (OCaml's
//   [Invalid_argument "Filename.chop_extension"]).

///|
/// Namespace for the functions of OCaml's [Filename] module.
pub enum Filename {}

///|
/// [Filename.current_dir_name]
pub let filename_current_dir_name : String = "."

///|
fn fname_is_dir_sep(s : String, i : Int32) -> Bool {
  s[i] == '/'
}

///|
fn fname_sub(s : String, start : Int32, len : Int32) -> String {
  s.unsafe_substring(start~, end=start + len)
}

///|
/// [Filename.concat dirname filename]
pub fn Filename::concat(dirname : String, filename : String) -> String {
  let l = dirname.length()
  if l == 0 || fname_is_dir_sep(dirname, l - 1) {
    dirname + filename
  } else {
    dirname + "/" + filename
  }
}

///|
/// [Filename.is_relative]
pub fn Filename::is_relative(n : String) -> Bool {
  n.length() < 1 || n[0] != '/'
}

///|
/// [Filename.is_implicit]
pub fn Filename::is_implicit(n : String) -> Bool {
  Filename::is_relative(n) &&
  (n.length() < 2 || fname_sub(n, 0, 2) != "./") &&
  (n.length() < 3 || fname_sub(n, 0, 3) != "../")
}

///|
/// [Filename.check_suffix name suff]
pub fn Filename::check_suffix(name : String, suff : String) -> Bool {
  name.has_suffix(suff)
}

///|
/// [Filename.basename]
pub fn Filename::basename(name : String) -> String {
  if name == "" {
    return filename_current_dir_name
  }
  // find_end
  let mut n = name.length() - 1
  while n >= 0 && fname_is_dir_sep(name, n) {
    n = n - 1
  }
  if n < 0 {
    return fname_sub(name, 0, 1)
  }
  // find_beg n (n + 1)
  let p = n + 1
  while n >= 0 && !fname_is_dir_sep(name, n) {
    n = n - 1
  }
  if n < 0 {
    fname_sub(name, 0, p)
  } else {
    fname_sub(name, n + 1, p - n - 1)
  }
}

///|
/// [Filename.dirname]
pub fn Filename::dirname(name : String) -> String {
  if name == "" {
    return filename_current_dir_name
  }
  // trailing_sep
  let mut n = name.length() - 1
  while n >= 0 && fname_is_dir_sep(name, n) {
    n = n - 1
  }
  if n < 0 {
    return fname_sub(name, 0, 1)
  }
  // base
  while n >= 0 && !fname_is_dir_sep(name, n) {
    n = n - 1
  }
  if n < 0 {
    return filename_current_dir_name
  }
  // intermediate_sep
  while n >= 0 && fname_is_dir_sep(name, n) {
    n = n - 1
  }
  if n < 0 {
    fname_sub(name, 0, 1)
  } else {
    fname_sub(name, 0, n + 1)
  }
}

///|
/// [Filename.extension_len]
fn fname_extension_len(name : String) -> Int32 {
  let mut i = name.length() - 1
  while i >= 0 && !fname_is_dir_sep(name, i) && name[i] != '.' {
    i = i - 1
  }
  if i < 0 || fname_is_dir_sep(name, i) {
    return 0
  }
  // check i (i - 1)
  let i0 = i
  let mut j = i - 1
  while j >= 0 && !fname_is_dir_sep(name, j) && name[j] == '.' {
    j = j - 1
  }
  if j < 0 || fname_is_dir_sep(name, j) {
    0
  } else {
    name.length() - i0
  }
}

///|
/// [Filename.chop_extension]
pub fn Filename::chop_extension(
  name : String,
) -> String raise @clib.InvalidArgument {
  let l = fname_extension_len(name)
  if l == 0 {
    raise @clib.InvalidArgument("Filename.chop_extension")
  }
  fname_sub(name, 0, name.length() - l)
}
