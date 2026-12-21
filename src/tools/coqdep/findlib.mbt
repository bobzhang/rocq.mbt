// Not a port of a Rocq file: the parts of the findlib library (modules
// Findlib, Fl_package_base, Fl_metascanner, Fl_split) that fl.ml uses
// ([init], [search_path], [package_directory], [package_meta_file],
// [package_property], [package_property_2], [package_deep_ancestors],
// [resolve_path], the exception [No_such_package]).
//
// The port has no Findlib (PORTING.md, Boot and sysinit), but the META
// files present on the search path are read as findlib reads them:
// - [init ~env_ocamlpath]: the search path is [env_ocamlpath] split at
//   [':'] (empty components dropped). There is no findlib.conf: findlib's
//   configured default path (the site-lib of an OCaml installation) is not
//   added.
// - A package [p.q.r] is looked up by its main name [p] in each directory
//   [d] of the search path, in order: [d/p/META] (package directory
//   [d/p]) then [d/META.p] (package directory [d]); its subpackages are the
//   [package "q" (...)] blocks of that file. The [directory] property, when
//   not empty, replaces the package directory (absolute) or is relative to
//   it (the parent's for a subpackage); the OCaml standard library
//   prefixes [^] and [+] are not supported (there is no OCaml standard
//   library: the rest of the string is taken as a relative path).
// - Properties ([package_property preds p v]): among the definitions
//   [v(preds') = "..."] of the package whose predicates are all satisfied
//   ([-x] means "x not in preds"), the one with the most predicates (the
//   first on ties), followed by the satisfied [v(...) += "..."] appendices,
//   separated by spaces; [Not_found] ([@clib.NotFound]) without a
//   satisfied [=] definition.
// - [package_deep_ancestors preds ps]: the packages [ps] and, recursively,
//   the packages named in their [requires] property (split in words at
//   blanks and commas), each after its requirements (depth-first);
//   [No_such_package (p, "required by `q'")] for a missing requirement,
//   [Package_loop p] for a cycle.
// - Statically linked packages: a package whose main name has no META file
//   on the search path is looked up among the libraries linked into this
//   program: [rocq-runtime] and its libraries ([rocq-runtime.kernel], ...,
//   [rocq-runtime.toplevel]), the OCaml libraries upstream's runtime links
//   ([zarith], [unix], [str], [dynlink], [threads], [findlib], ...), and the
//   plugins registered with [Mltop::declare_static_plugin] (all their
//   dependencies registered too). Such a package has no requirements, no
//   properties, no directory and no META file ([FlPackage::linked]); Fl
//   produces no file dependency for it. Any other package is
//   [No_such_package (p, "")].

///|
/// A definition [var(preds) = value] or [var(preds) += value] of a META
/// file ([Fl_metascanner.pkg_definition]); a predicate is [(true, n)] for
/// [n] and [(false, n)] for [-n].
priv struct MetaDef {
  vname : String
  preds : Array[(Bool, String)]
  append : Bool
  value : String
}

///|
/// A package of a META file ([Fl_metascanner.pkg_expr]).
priv struct MetaPkg {
  defs : Array[MetaDef]
  children : Array[(String, MetaPkg)]
}

///|
/// A package found by [find_package].
priv struct FlPackage {
  name : String
  dir : String
  meta_file : String
  defs : Array[MetaDef]
  linked : Bool
}

///|
/// [Fl_package_base.No_such_package], [Fl_package_base.Package_loop]
priv suberror FindlibError {
  NoSuchPackage(String, String)
  PackageLoop(String)
}

///|
impl Show for FindlibError with fn output(self, logger) {
  match self {
    NoSuchPackage(p, m) =>
      logger.write_string(
        "Fl_package_base.No_such_package(\"" +
        @clib.CString::escaped(p) +
        "\", \"" +
        @clib.CString::escaped(m) +
        "\")",
      )
    PackageLoop(p) =>
      logger.write_string(
        "Fl_package_base.Package_loop(\"" + @clib.CString::escaped(p) + "\")",
      )
  }
}

///|
let fl_search_path : Ref[Array[String]] = Ref([])

///|
/// The META file of each main package name looked up: its path, the
/// package directory and the parsed file ([None]: no META file).
let fl_meta_cache : @hashmap.HashMap[String, (String, String, MetaPkg)?] = @hashmap.HashMap::new()

///|
/// [Findlib.init ~env_ocamlpath ()]
fn findlib_init_path(env_ocamlpath~ : String) -> Unit {
  fl_search_path.val = env_ocamlpath
    .split(":")
    .filter(s => s != "")
    .map(s => s.to_owned())
    .to_array()
  fl_meta_cache.clear()
}

///|
/// [Findlib.search_path ()]
fn findlib_search_path() -> Array[String] {
  fl_search_path.val
}

// META files (Fl_metascanner)

///|
priv enum MetaTok {
  TName(String)
  TString(String)
  TLParen
  TRParen
  TComma
  TEqual
  TPlusEq
  TMinus
  TEof
}

///|
fn meta_is_name_char(c : Char) -> Bool {
  (c >= 'a' && c <= 'z') ||
  (c >= 'A' && c <= 'Z') ||
  (c >= '0' && c <= '9') ||
  c == '_' ||
  c == '.'
}

///|
fn[T] meta_syntax_error(file : String) -> T raise {
  raise Failure("Syntax error in META file " + file)
}

///|
fn meta_tokens(file : String, s : String) -> Array[MetaTok] raise {
  let toks = []
  let chars = s.to_array()
  let n = chars.length()
  let mut i = 0
  while i < n {
    let c = chars[i]
    match c {
      ' ' | '\t' | '\r' | '\n' => i = i + 1
      '#' =>
        while i < n && chars[i] != '\n' {
          i = i + 1
        }
      '(' => {
        toks.push(TLParen)
        i = i + 1
      }
      ')' => {
        toks.push(TRParen)
        i = i + 1
      }
      ',' => {
        toks.push(TComma)
        i = i + 1
      }
      '=' => {
        toks.push(TEqual)
        i = i + 1
      }
      '-' => {
        toks.push(TMinus)
        i = i + 1
      }
      '+' =>
        if i + 1 < n && chars[i + 1] == '=' {
          toks.push(TPlusEq)
          i = i + 2
        } else {
          meta_syntax_error(file)
        }
      '"' => {
        let buf = StringBuilder::StringBuilder()
        i = i + 1
        while true {
          if i >= n {
            meta_syntax_error(file)
          }
          let c = chars[i]
          if c == '"' {
            i = i + 1
            break
          }
          if c == '\\' && i + 1 < n {
            buf.write_char(chars[i + 1])
            i = i + 2
          } else {
            buf.write_char(c)
            i = i + 1
          }
        }
        toks.push(TString(buf.to_string()))
      }
      c if meta_is_name_char(c) => {
        let buf = StringBuilder::StringBuilder()
        while i < n && meta_is_name_char(chars[i]) {
          buf.write_char(chars[i])
          i = i + 1
        }
        toks.push(TName(buf.to_string()))
      }
      _ => meta_syntax_error(file)
    }
  }
  toks.push(TEof)
  toks
}

///|
/// Parse the entries of a package from [toks[pos]] up to [TRParen] (when
/// [nested]) or [TEof]; returns the package and the position after it.
fn meta_parse_pkg(
  file : String,
  toks : Array[MetaTok],
  pos : Int32,
  nested : Bool,
) -> (MetaPkg, Int32) raise {
  let defs = []
  let children = []
  let mut pos = pos
  while true {
    match toks[pos] {
      TRParen if nested => return ({ defs, children, }, pos + 1)
      TEof if !nested => return ({ defs, children, }, pos)
      TName("package") =>
        // ([TEof] ends [toks]: [toks[pos + 1]] exists)
        match (toks[pos + 1], toks.get(pos + 2)) {
          (TString(name), Some(TLParen)) => {
            let (child, p) = meta_parse_pkg(file, toks, pos + 3, true)
            children.push((name, child))
            pos = p
          }
          _ => meta_syntax_error(file)
        }
      TName(vname) => {
        pos = pos + 1
        let preds = []
        if toks[pos] is TLParen {
          pos = pos + 1
          while true {
            match toks[pos] {
              TName(n) => {
                preds.push((true, n))
                pos = pos + 1
              }
              TMinus =>
                match toks[pos + 1] {
                  TName(n) => {
                    preds.push((false, n))
                    pos = pos + 2
                  }
                  _ => meta_syntax_error(file)
                }
              _ => meta_syntax_error(file)
            }
            match toks[pos] {
              TComma => pos = pos + 1
              TRParen => {
                pos = pos + 1
                break
              }
              _ => meta_syntax_error(file)
            }
          }
        }
        let append = match toks[pos] {
          TEqual => false
          TPlusEq => true
          _ => meta_syntax_error(file)
        }
        match toks[pos + 1] {
          TString(value) => defs.push({ vname, preds, append, value, })
          _ => meta_syntax_error(file)
        }
        pos = pos + 2
      }
      _ => meta_syntax_error(file)
    }
  }
  panic()
}

///|
/// [Fl_metascanner.lookup_2 vname preds defs]
fn meta_lookup_2(
  vname : String,
  preds : Array[String],
  defs : Array[MetaDef],
) -> (String, Array[(Bool, String)]) raise @clib.NotFound {
  let fulfills = (formal : Array[(Bool, String)]) => {
    formal.iter().all(fp => preds.contains(fp.1) == fp.0)
  }
  let mut best : MetaDef? = None
  for d in defs {
    if d.vname == vname && !d.append && fulfills(d.preds) {
      match best {
        Some(b) if b.preds.length() >= d.preds.length() => ()
        _ => best = Some(d)
      }
    }
  }
  guard best is Some(b) else { raise @clib.NotFound }
  let mut value = b.value
  for d in defs {
    if d.vname == vname && d.append && fulfills(d.preds) {
      value = value + " " + d.value
    }
  }
  (value, b.preds)
}

///|
/// The META file of the main package [main]: [(file, package directory,
/// contents)].
fn meta_of_main(main : String) -> (String, String, MetaPkg)? raise {
  match fl_meta_cache.get(main) {
    Some(r) => return r
    None => ()
  }
  let mut res = None
  for dir in fl_search_path.val {
    let package_dir = @boot.Filename::concat(dir, main)
    let meta_file_1 = @boot.Filename::concat(package_dir, "META")
    let meta_file_2 = @boot.Filename::concat(dir, "META." + main)
    let found = if sys_file_exists(meta_file_1) {
      Some((meta_file_1, package_dir))
    } else if sys_file_exists(meta_file_2) {
      Some((meta_file_2, dir))
    } else {
      None
    }
    match found {
      Some((file, pdir)) => {
        let contents = @utf8.decode_lossy(read_whole_file(file))
        let (pkg, _) = meta_parse_pkg(
          file,
          meta_tokens(file, contents),
          0,
          false,
        )
        res = Some((file, pdir, pkg))
        break
      }
      None => ()
    }
  }
  fl_meta_cache.set(main, res)
  res
}

///|
/// The directory given by the [directory] property of [defs], relative to
/// [parent_dir].
fn meta_directory(defs : Array[MetaDef], parent_dir : String) -> String {
  let d = meta_lookup_2("directory", [], defs).0 catch { _ => "" }
  if d == "" {
    parent_dir
  } else {
    let d = if d[0] == '^' || d[0] == '+' {
      str_sub(d, 1, d.length() - 1)
    } else {
      d
    }
    if @boot.Filename::is_relative(d) {
      @boot.Filename::concat(parent_dir, d)
    } else {
      d
    }
  }
}

///|
/// The libraries of the program (see the header).
let fl_linked_libraries : Array[String] = [
  "rocq-runtime", "rocq-runtime.config", "rocq-runtime.boot", "rocq-runtime.clib",
  "rocq-runtime.lib", "rocq-runtime.gramlib", "rocq-runtime.kernel", "rocq-runtime.library",
  "rocq-runtime.engine", "rocq-runtime.pretyping", "rocq-runtime.interp", "rocq-runtime.proofs",
  "rocq-runtime.parsing", "rocq-runtime.printing", "rocq-runtime.tactics", "rocq-runtime.vernac",
  "rocq-runtime.stm", "rocq-runtime.sysinit", "rocq-runtime.toplevel", "zarith",
  "unix", "str", "dynlink", "threads", "threads.posix", "findlib", "findlib.internal",
  "findlib.dynload",
]

///|
/// Is [name] linked into this program (see the header)?
fn fl_is_linked(name : String) -> Bool {
  if fl_linked_libraries.contains(name) {
    return true
  }
  let _ = @vernac.PluginSpec::add_deps(
    @list.List([@vernac.PluginSpec::of_package(name)]),
  ) catch {
    _ => return false
  }
  true
}

///|
/// Find the package [name] ([Fl_package_base.query]).
fn find_package(name : String) -> FlPackage raise {
  let path = name.split(".").map(s => s.to_owned()).to_array()
  let main = path[0]
  match meta_of_main(main) {
    None =>
      if fl_is_linked(name) {
        { name, dir: "", meta_file: "", defs: [], linked: true, }
      } else {
        raise NoSuchPackage(name, "")
      }
    Some((file, pdir, pkg)) => {
      let mut pkg = pkg
      let mut dir = meta_directory(pkg.defs, pdir)
      for i in 1..<path.length() {
        let sub = path[i]
        let mut child = None
        for c in pkg.children {
          if c.0 == sub {
            child = Some(c.1)
          }
        }
        match child {
          Some(c) => {
            pkg = c
            dir = meta_directory(c.defs, dir)
          }
          None => raise NoSuchPackage(name, "")
        }
      }
      { name, dir, meta_file: file, defs: pkg.defs, linked: false, }
    }
  }
}

///|
/// [Findlib.package_directory p]
fn package_directory(name : String) -> String raise {
  find_package(name).dir
}

///|
/// [Findlib.package_meta_file p]
fn package_meta_file(name : String) -> String raise {
  find_package(name).meta_file
}

///|
/// [Findlib.package_property preds p v]
fn package_property(
  preds : Array[String],
  name : String,
  vname : String,
) -> String raise {
  meta_lookup_2(vname, preds, find_package(name).defs).0
}

///|
/// [Findlib.package_property_2 preds p v]
fn package_property_2(
  preds : Array[String],
  name : String,
  vname : String,
) -> (String, Array[(Bool, String)]) raise {
  meta_lookup_2(vname, preds, find_package(name).defs)
}

///|
/// [Findlib.package_deep_ancestors preds ps]
fn package_deep_ancestors(
  preds : Array[String],
  pkgs : Array[String],
) -> Array[String] raise {
  let res = []
  let done = @hashset.HashSet::new()
  let visiting = @hashset.HashSet::new()
  for p in pkgs {
    fl_visit(preds, p, None, res, done, visiting)
  }
  res
}

///|
fn fl_visit(
  preds : Array[String],
  p : String,
  parent : String?,
  res : Array[String],
  done : @hashset.HashSet[String],
  visiting : @hashset.HashSet[String],
) -> Unit raise {
  if done.contains(p) {
    return
  }
  if visiting.contains(p) {
    raise PackageLoop(p)
  }
  visiting.insert(p)
  let pkg = find_package(p) catch {
    NoSuchPackage(_, _) as e =>
      match parent {
        Some(q) => raise NoSuchPackage(p, "required by `" + q + "'")
        None => raise e
      }
    e => raise e
  }
  let requires = meta_lookup_2("requires", preds, pkg.defs).0 catch { _ => "" }
  for r in fl_split_in_words(requires) {
    fl_visit(preds, r, Some(p), res, done, visiting)
  }
  visiting.remove(p)
  done.insert(p)
  res.push(p)
}

///|
/// [Findlib.resolve_path ~base p]
fn resolve_path(base~ : String, p : String) -> String {
  if p == "" {
    base
  } else if p[0] == '^' || p[0] == '+' {
    str_sub(p, 1, p.length() - 1)
  } else if @boot.Filename::is_relative(p) {
    @boot.Filename::concat(base, p)
  } else {
    p
  }
}
