// The in-memory file system of the browser entry: the operating-system
// hooks that src/toplevel/os_hooks.mbt installs on moonbitlang/x/fs for
// the native driver, here on a map from absolute paths to contents (the
// browser has no file system). The compiled libraries (.vo files) are
// added by the page before [init] ([add_file]); the files written by Rocq
// (Extraction "file.ml", Redirect, ...) are kept in the same map and
// reported to the page by the commands that write them.

///|
/// The contents of the files, by normalised absolute path.
let mem_files : Map[String, Bytes] = Map([])

///|
/// The directories: "/", the parents of the files and those created by
/// [mkdir].
let mem_dirs : Map[String, Unit] = Map([("/", ())])

///|
/// The files written (closed) since [take_written_files], in writing
/// order, with their contents.
let mem_written : Array[(String, String)] = []

///|
/// The current directory ([Sys.getcwd]); [Sys.chdir] changes it.
let mem_cwd : Ref[String] = Ref("/")

///|
/// The absolute normalised form of [p]: relative to [mem_cwd], without
/// empty, "." and ".." components.
fn mem_norm(p : String) -> String {
  let full = if p.has_prefix("/") { p } else { mem_cwd.val + "/" + p }
  let parts : Array[String] = []
  for c in full.split("/") {
    match c.to_owned() {
      "" | "." => ()
      ".." => ignore(parts.pop())
      c => parts.push(c)
    }
  }
  "/" + parts.join("/")
}

///|
/// The parent directory of a normalised path.
fn mem_dirname(p : String) -> String {
  match p.rev_find("/") {
    Some(0) | None => "/"
    Some(i) => p.unsafe_substring(start=0, end=i)
  }
}

///|
/// The last component of a normalised path.
fn mem_basename(p : String) -> String {
  match p.rev_find("/") {
    Some(i) => p.unsafe_substring(start=i + 1, end=p.length())
    None => p
  }
}

///|
/// Record [d] and its ancestors as directories.
fn mem_add_dirs(d : String) -> Unit {
  let mut d = d
  while !mem_dirs.contains(d) {
    mem_dirs.set(d, ())
    d = mem_dirname(d)
  }
}

///|
/// Add (or replace) the file [path] with [contents].
pub fn mem_add_file(path : String, contents : Bytes) -> Unit {
  let p = mem_norm(path)
  mem_files.set(p, contents)
  mem_add_dirs(mem_dirname(p))
}

///|
/// The contents of the file [path], if it exists.
pub fn mem_find_file(path : String) -> Bytes? {
  mem_files.get(mem_norm(path))
}

///|
/// The files written since the previous call, and forget them.
pub fn take_written_files() -> Array[(String, String)] {
  let r = mem_written.copy()
  mem_written.clear()
  r
}

///|
fn mem_no_such_file(p : String) -> @vernac.SysError {
  SysError(p + ": No such file or directory")
}

///|
/// The file system of Loadpath ([Sys.getcwd], [Sys.file_exists], ...).
fn mem_file_system() -> @vernac.FileSystem {
  {
    getcwd: () => mem_cwd.val,
    chdir: d => {
      let p = mem_norm(d)
      if !mem_dirs.contains(p) {
        raise mem_no_such_file(d)
      }
      mem_cwd.val = p
    },
    file_exists: p => {
      let p = mem_norm(p)
      mem_dirs.contains(p) || mem_files.contains(p)
    },
    is_directory: p => {
      let n = mem_norm(p)
      if mem_dirs.contains(n) {
        true
      } else if mem_files.contains(n) {
        false
      } else {
        raise mem_no_such_file(p)
      }
    },
    readdir: d => {
      let n = mem_norm(d)
      if !mem_dirs.contains(n) {
        raise mem_no_such_file(d)
      }
      let entries = []
      for e, _ in mem_dirs {
        if e != n && mem_dirname(e) == n {
          entries.push(mem_basename(e))
        }
      }
      for f, _ in mem_files {
        if mem_dirname(f) == n {
          entries.push(mem_basename(f))
        }
      }
      entries
    },
    stat: p => {
      let n = mem_norm(p)
      if mem_dirs.contains(n) {
        { st_kind: StatDir, st_size: 0L, }
      } else {
        match mem_files.get(n) {
          Some(b) => { st_kind: StatReg, st_size: b.length().to_int64(), }
          None =>
            raise @vernac.UnixError(
              "No such file or directory (stat, " + p + ")",
            )
        }
      }
    },
  }
}

///|
/// [open_in] + read the whole file (UTF-8).
fn mem_read_file(path : String) -> String raise @vernac.SysError {
  match mem_find_file(path) {
    Some(b) => @utf8.decode_lossy(b)
    None => raise mem_no_such_file(path)
  }
}

///|
/// An output channel writing to the file [path] of the in-memory file
/// system; the file is (re)written at each [flush] and [close], and
/// reported by [take_written_files] when it is closed. Without
/// [truncate], the new contents overwrite the start of the old ones, as
/// OCaml's [open_out_gen] without [Open_append].
fn mem_open_out(
  path : String,
  truncate~ : Bool = true,
) -> @vernac.OutChannel raise @vernac.SysError {
  let p = mem_norm(path)
  if !mem_dirs.contains(mem_dirname(p)) {
    raise mem_no_such_file(path)
  }
  if mem_dirs.contains(p) {
    raise SysError(path + ": Is a directory")
  }
  let old = if truncate {
    ""
  } else {
    match mem_files.get(p) {
      Some(b) => @utf8.decode_lossy(b)
      None => ""
    }
  }
  let buf = StringBuilder()
  let closed = Ref(false)
  let write = () => {
    let s = buf.to_string()
    let s = if s.length() < old.length() {
      s + old.unsafe_substring(start=s.length(), end=old.length())
    } else {
      s
    }
    mem_files.set(p, @utf8.encode(s))
  }
  write()
  {
    output_string: s => if !closed.val { buf.write_string(s) },
    flush: () => if !closed.val { write() },
    close: () => {
      if !closed.val {
        write()
        closed.val = true
        mem_written.push((p, buf.to_string()))
      }
    },
  }
}

///|
/// Install the hooks of the lower layers on the in-memory file system (the
/// counterpart of [@toplevel.install_os_hooks]).
fn mem_install_hooks() -> Unit {
  @vernac.set_file_system(mem_file_system())
  @vernac.set_source_file_reader(f => mem_read_file(f))
  ignore(@boot.Util::set_file_reader(f => mem_read_file(f)))
  @vernac.set_output_file_system({
    mkdir: d => {
      let p = mem_norm(d)
      if mem_dirs.contains(p) || mem_files.contains(p) {
        raise @vernac.SysError(d + ": File exists")
      }
      if !mem_dirs.contains(mem_dirname(p)) {
        raise mem_no_such_file(d)
      }
      mem_dirs.set(p, ())
    },
    open_out: (p, truncate) => mem_open_out(p, truncate~),
  })
  @vernac.set_dump_universes_writer((file, contents) => {
    let ch = mem_open_out(file)
    (ch.output_string)(contents)
    (ch.close)()
  })
  @interp.set_glob_open_out(f => {
    let ch = mem_open_out(f)
    {
      output_string: s => (ch.output_string)(s),
      close_out: () => (ch.close)(),
    }
  })
  // no MD5 in the browser entry: the digest only names the .glob file of
  // a compilation, which never happens here
  @interp.set_glob_digest_file(f => {
    guard mem_find_file(f) is Some(b) else { raise mem_no_such_file(f) }
    b.length().to_string()
  })
  @vernac.Library::set_library_store({
    save: (f, vo) => mem_add_file(f, vo),
    load: f => {
      guard mem_find_file(f) is Some(b) else { raise mem_no_such_file(f) }
      b
    },
  })
}
