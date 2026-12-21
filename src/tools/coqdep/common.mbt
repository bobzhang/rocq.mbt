// Port of tools/coqdep/lib/common.ml
//
// Deviations:
// - [vAccu.map] ([CString.Map]) is a hash map (only looked up), updated in
//   place (the [vAccu] values are used linearly); [VCache]
//   (a set only tested for membership) is a hash set of encoded keys.
// - Files are read whole ([read_whole_file]); [with_in_descr]'s
//   [Unix.openfile] error is the message of the failed read
//   ([Error.cannot_open fname msg]). [get_loc] reads the file again, as
//   upstream.
// - [compute_deps] returns the array of the file names; the caller
//   (rocqdep_main.mbt) computes and prints the dependencies of each file in
//   turn, as upstream's lazy [Seq] does (the warnings of a file are printed
//   between the lines of the previous and of that file).
// - [findlib_init] ([Findlib.init], see findlib.mbt) also forgets
//   [Fl.static_libs]. [Sys.unix] is true.
// - [init]'s [~warn_ignored_coqlib] is [CWarnings.warn_ignored_coqlib]
//   (whose warning is created by src/sysinit, see io.mbt).
// - In [sort], [open_in] failing is [Sys_error] ([SysErr]) and the lexer's
//   exceptions other than [Fin_fichier] escape, as upstream.

///|
/// [get_loc f { Lexer.loc_start; loc_end }]: count newlines to get a nice
/// error location instead of raw chars.
fn get_loc(f : String, loc : LexLoc) -> @lib.Loc raise {
  let ch = read_whole_file(f)
  let start = loc.loc_start
  let mut lnum = 1
  let mut bol = 0
  let mut read = 0
  while read != start {
    if read >= ch.length() {
      raise Failure("End_of_file")
    }
    if ch[read] == b'\n' {
      lnum = lnum + 1
      bol = read + 1
    }
    read = read + 1
  }
  {
    fname: InFile(dirpath=None, file=f),
    line_nb: lnum,
    bol_pos: bol,
    bp: start,
    ep: loc.loc_end,
    // not used by printing
    line_nb_last: 0,
    bol_pos_last: 0,
  }
}

///|
/// [vAccu]: Rocq files specified on the command line: [acc] holds the full
/// filenames, with only their extension removed (in reverse order of
/// addition, as OCaml's list); [map] maps the absolute version of each
/// (via getcwd) to it.
priv struct VAccu {
  acc : @list.List[String]
  map : @hashmap.HashMap[String, String]
}

///|
/// [add_vAccu (f, f') vAccu]
fn add_vaccu(f : String, f2 : String, vaccu : VAccu) -> VAccu {
  let acc = vaccu.acc.prepend(f)
  // [vAccu] is used linearly: the map is updated in place
  vaccu.map.set(f2, f)
  { acc, map: vaccu.map, }
}

///|
/// [empty_vAccu]
fn empty_vaccu() -> VAccu {
  { acc: @list.List([]), map: @hashmap.HashMap::new(), }
}

///|
/// [filename_concat ~separator_hack dir name]
fn filename_concat(
  separator_hack~ : Bool,
  dir : String,
  name : String,
) -> String {
  if separator_hack {
    sys_slash(dir, name)
  } else {
    @boot.Filename::concat(dir, name)
  }
}

///|
/// [canonize ~separator_hack vAccu f]: this is used to overcome makefile
/// limitations w.r.t. filenames, (bar/../foo is not the same than ./foo for
/// make) but it is a crude hack and we should remove it, and instead
/// require users to follow the same naming convention.
fn canonize(separator_hack~ : Bool, vaccu : VAccu, f : LFilename) -> String {
  let dir = f.dirname()
  let f = f.repr()
  let f2 = filename_concat(separator_hack~, dir, @boot.Filename::basename(f))
  match vaccu.map.get(f2) {
    None => f
    Some(f) => f
  }
}

///|
/// [what]
priv enum What {
  Library
  External
}

///|
/// [str_of_what]
fn str_of_what(w : What) -> String {
  match w {
    Library => "library"
    External => "external file"
  }
}

///|
/// [warning_module_notfound]
let warning_module_notfound : @lib.WarnMsg[
  (What, Array[String]?, Array[String]),
] = cw_create_shared(
  name="module-not-found",
  category=@lib.CoreCategories::filesystem(),
  x => {
    let (what, from, s) = x
    @lib.str(str_of_what(what)) +
    @lib.spc() +
    @lib.str(s.join(".")) +
    @lib.str(" is required") +
    @lib.pr_opt(
      (pth : Array[String]) => @lib.str("from root ") + @lib.str(pth.join(".")),
      from,
    ) +
    @lib.str(" and has not been found in the loadpath!")
  },
)

///|
/// [warn_if_clash ?what exact file dir f1 l]
fn warn_if_clash(
  what~ : What = Library,
  exact : Bool,
  file : String,
  dir : Array[String],
  f1 : LFilename,
  l : Array[LFilename],
) -> Unit {
  match l {
    [] => ()
    [f2, .. fl] => {
      let f1 = f1.repr()
      let f2 = f2.repr()
      let fl = fl.map(f => f.repr())
      let f = match what {
        Library => @boot.Filename::basename(f1) + ".v"
        External => @boot.Filename::basename(f1)
      }
      let what = str_of_what(what)
      let d1 = @boot.Filename::dirname(f1)
      let d2 = @boot.Filename::dirname(f2)
      let dl = fl.map(@boot.Filename::dirname).rev()
      if exact {
        eprintf(
          "*** Warning: in file \{file}, \n    required \{what} \{dir.join(".")} exactly matches several files in path\n    (found \{f} in ",
        )
        for s in dl {
          eprintf(s + ", ")
        }
        eprintf("\{d2} and \{d1}; used the latter).\n")
      } else {
        eprintf(
          "*** Warning: in file \{file}, \n    required \{what} \{dir.join(".")} matches several files in path\n    (found \{f} in ",
        )
        for s in dl {
          eprintf(s + ", ")
        }
        eprintf("\{d2} and \{d1}; Require will fail).\n")
      }
    }
  }
}

///|
/// [safe_assoc ?warn_clashes st ?what from file k]
fn safe_assoc(
  warn_clashes~ : Bool = true,
  st : LpState,
  what~ : What = Library,
  from : Array[String]?,
  file : String,
  k : Array[String],
) -> Array[LFilename]? {
  let search = match what {
    Library => search_v_known(st, from?, k)
    External => search_other_known(st, from?, k)
  }
  match search {
    None => None
    Some(ExactMatches(fs)) => {
      let f = fs.point
      let l = fs.files.remove(f)
      let l = l.to_array()
      if warn_clashes {
        warn_if_clash(what~, true, file, k, f, l)
      }
      Some([f])
    }
    Some(PartialMatchesInSameRoot(_root, l)) => {
      let l = l.files.to_array()
      let all = l.copy()
      all.sort_by((f1, f2) => @clib.CString::compare(f1.repr(), f2.repr()))
      guard all is [f, .. l] else { abort("assert false") }
      // If several files match, it will fail at Require;
      // To be "fair", in rocq dep, we add dependencies on all matching files
      if warn_clashes {
        warn_if_clash(what~, false, file, k, f, l.to_owned())
      }
      Some(all)
    }
  }
}

///|
/// [file_name ~separator_hack s d]
fn file_name(separator_hack~ : Bool, s : String, d : String?) -> String {
  match d {
    None => s
    Some(d) => filename_concat(separator_hack~, d, s)
  }
}

///|
/// [VData.t] as a key of the visited set.
fn vdata_key(from : Array[String]?, str : Array[String]) -> String {
  let f = match from {
    None => "N"
    Some(l) => "S" + l.join("\u{0}")
  }
  f + "\u{1}" + str.join("\u{0}")
}

///|
/// [coq_to_stdlib from strl]
fn coq_to_stdlib(
  from : Array[String]?,
  strl : Array[(LexLoc, Array[String])],
) -> (Array[String]?, Array[(LexLoc, Array[String])]) {
  let tr_qualid = (l : Array[String]) => {
    match l {
      ["Coq", .. l] => ["Stdlib", ..l]
      l => l
    }
  }
  match from {
    Some(from) => (Some(tr_qualid(from)), strl)
    None => (None, strl.map(x => (x.0, tr_qualid(x.1))))
  }
}

///|
/// [with_in_descr ~fname f]: the contents of [fname].
fn with_in_descr(fname~ : String) -> Bytes raise CoqdepError {
  @fs.read_file_to_bytes(fname) catch {
    e => cannot_open(fname, io_error_message(e))
  }
}

///|
/// [State.t]
priv struct CState {
  loadpath : LpState
  separator_hack : Bool
  vaccu : VAccu
}

///|
/// [find_dependencies st basename] (recursive because of Load)
fn find_dependencies(st : CState, basename : String) -> Array[Dep] raise {
  let { vaccu, separator_hack, loadpath, } = st
  // Visited marks
  let visited_package = @hashset.HashSet::new()
  let visited_v = @hashset.HashSet::new()
  let should_visit_v_and_mark = (from : Array[String]?, str : Array[String]) => {
    let k = vdata_key(from, str)
    if !visited_v.contains(k) {
      visited_v.insert(k)
      true
    } else {
      false
    }
  }
  // Output: dependencies found
  let mut dependencies : @sorted_set.SortedSet[Dep] = @sorted_set.SortedSet::empty()
  let add_dep = (dep : Dep) => dependencies = dependencies.insert(dep)
  let add_dep_other = (s : String) => add_dep(Other(s))
  // Reading file contents
  let f = basename + ".v"
  let chan = with_in_descr(fname=f)
  let buf = Lexbuf::from_bytes(chan)
  while true {
    let tok = coq_action(buf) catch {
      FinFichier => return dependencies.to_array()
      SyntaxError(loc) => cannot_parse(loc=get_loc(f, loc))
      e => raise e
    }
    match tok {
      Require(from, strl) => {
        let (from, strl) = coq_to_stdlib(from, strl)
        for x in strl {
          let (loc, str) = x
          if should_visit_v_and_mark(from, str) {
            let files = safe_assoc(loadpath, from, f, str)
            let files = match (from, files) {
              (Some(_), _) | (None, Some(_)) => files
              (None, None) => safe_assoc(loadpath, Some(["Stdlib"]), f, str)
            }
            match files {
              Some(files) =>
                for file_str in files {
                  let file_str = canonize(separator_hack~, vaccu, file_str)
                  add_dep(Require(file_str))
                }
              None =>
                if !is_in_coqlib(loadpath, from?, str) {
                  warning_module_notfound.warn(
                    (Library, from, str),
                    loc=get_loc(f, loc),
                  )
                }
            }
          }
        }
      }
      Declare(sl) =>
        for dep in sl {
          if !visited_package.contains(dep) {
            visited_package.insert(dep)
            add_dep(Ml(dep))
          }
        }
      Load(file) => {
        let canon = match file {
          Logical(str) =>
            if should_visit_v_and_mark(None, [str]) {
              safe_assoc(loadpath, None, f, [str])
            } else {
              None
            }
          Physical(str) =>
            if @boot.Filename::basename(str) == str {
              if should_visit_v_and_mark(None, [str]) {
                safe_assoc(loadpath, None, f, [str])
              } else {
                None
              }
            } else {
              let ans = canonize(separator_hack~, vaccu, LFilename::make(str))
              Some([LFilename::make(ans)])
            }
        }
        match canon {
          None => ()
          Some(l) =>
            for canon in l {
              let canon = canon.repr()
              add_dep_other("\{canon}.v")
              let deps = find_dependencies(st, canon)
              deps.each(add_dep)
            }
        }
      }
      External(loc, from, str) =>
        match safe_assoc(loadpath, what=External, Some(from), f, [str]) {
          Some([file, ..]) =>
            add_dep(Other(canonize(separator_hack~, vaccu, file)))
          Some([]) => abort("assert false")
          None =>
            if !is_other_in_coqlib(loadpath, from~, [str]) {
              warning_module_notfound.warn(
                (External, Some(from), [str]),
                loc=get_loc(f, loc),
              )
            }
        }
    }
  }
  panic()
}

///|
/// [compute_deps st]: the files whose dependencies are computed, in order
/// (see the header).
fn compute_deps(st : CState) -> Array[String] {
  st.vaccu.acc.rev().to_array()
}

///|
/// [mk_dep name] of [compute_deps]
fn mk_dep(st : CState, name : String) -> DepInfo raise {
  DepInfo::make(name~, deps=find_dependencies(st, name))
}

///|
/// [treat_file ~separator_hack vAccu old_dirname old_name]
fn treat_file(
  separator_hack~ : Bool,
  vaccu : VAccu,
  old_dirname : String?,
  old_name : String,
) -> VAccu raise {
  let name = @boot.Filename::basename(old_name)
  let new_dirname = @boot.Filename::dirname(old_name)
  let dirname = match (old_dirname, new_dirname) {
    (d, ".") => d
    // EGJA: We should disable this buggy normalization stuff for
    // "./foo -> foo" but it breaks dune coq.theory!
    (None, d) => Some(d)
    (Some(d1), d2) => Some(filename_concat(separator_hack~, d1, d2))
  }
  let complete_name = file_name(separator_hack~, name, dirname)
  let stat_res = unix_stat_kind(complete_name) catch {
    SysErr(msg) => cannot_open(complete_name, msg)
  }
  match stat_res {
    S_DIR =>
      if name[0] == '.' {
        vaccu
      } else {
        let newdirname = match dirname {
          None => name
          Some(d) => filename_concat(separator_hack~, d, name)
        }
        let mut vaccu = vaccu
        for x in sys_readdir(complete_name) {
          vaccu = treat_file(separator_hack~, vaccu, Some(newdirname), x)
        }
        vaccu
      }
    S_REG =>
      match get_extension(name, [".v"]) {
        (base, ".v") => {
          let name = file_name(separator_hack~, base, dirname)
          let absname = absolute_file_name(
            filename_concat=(d, n) => filename_concat(separator_hack~, d, n),
            base,
            dirname,
          )
          add_vaccu(name, absname, vaccu)
        }
        _ => vaccu
      }
    S_OTHER => vaccu
  }
}

///|
/// [treat_file_command_line st old_name]
fn treat_file_command_line(st : CState, old_name : String) -> CState raise {
  let vaccu = treat_file(
    separator_hack=st.separator_hack,
    st.vaccu,
    None,
    old_name,
  )
  { ..st, vaccu, }
}

///|
/// [sort st]: outputs `.v` files required by others.
fn sort(st : CState) -> Unit raise {
  let { vaccu, separator_hack, loadpath, } = st
  let seen = @hashset.HashSet::new()
  for name in vaccu.acc {
    sort_loop(vaccu, separator_hack, loadpath, seen, LFilename::make(name))
  }
}

///|
/// [loop file] of [sort]
fn sort_loop(
  vaccu : VAccu,
  separator_hack : Bool,
  loadpath : LpState,
  seen : @hashset.HashSet[String],
  file : LFilename,
) -> Unit raise {
  let file = canonize(separator_hack~, vaccu, file)
  if !seen.contains(file) {
    seen.insert(file)
    let cin = read_whole_file(file + ".v")
    let lb = Lexbuf::from_bytes(cin)
    while true {
      let tok = coq_action(lb) catch {
        FinFichier => {
          std_formatter_print("\{file}.v ")
          return
        }
        e => raise e
      }
      match tok {
        Require(from, sl) =>
          for x in sl {
            match safe_assoc(warn_clashes=false, loadpath, from, file, x.1) {
              None => ()
              Some(l) =>
                for f in l {
                  sort_loop(vaccu, separator_hack, loadpath, seen, f)
                }
            }
          }
        _ => ()
      }
    }
  }
}

///|
/// [add_include st (rc, r, ln)]
fn add_include(st : LpState, x : (Bool, String, String)) -> Unit raise {
  let (rc, r, ln) = x
  if rc {
    add_r_include(st, r, ln)
  } else {
    add_q_include(st, r, ln)
  }
}

///|
/// [Rocq_package.resolve ps] (lib/rocq_package.ml) over the Findlib of
/// rocq dep (findlib.mbt), which [findlib_init] configured: the packages
/// [ps] and their dependencies, those with a "rocqpath" field.
fn rocq_package_resolve(
  ps : Array[String],
) -> Array[@sysinit.RocqPackage] raise {
  if ps.is_empty() {
    return []
  }
  let ps = package_deep_ancestors([], ps) catch {
    NoSuchPackage(p, _) =>
      @lib.CErrors::user_err(
        @lib.str("Failed to locate package ") + @lib.str(p),
      )
    PackageLoop(p) =>
      @lib.CErrors::user_err(
        @lib.str("Dependency loop on package: ") + @lib.str(p),
      )
    e => raise e
  }
  let query = (p : String) => {
    let p = find_package(p) catch {
      NoSuchPackage(p, _) =>
        @lib.CErrors::user_err(
          @lib.str("Failed to query package: ") + @lib.str(p),
        )
      e => raise e
    }
    let (logpath, _) = meta_lookup_2("rocqpath", [], p.defs) catch {
      @clib.NotFound => return None
    }
    let dir = @boot.Filename::concat(p.dir, "rocq.d")
    Some(@sysinit.RocqPackage::{ name: p.name, dir, logpath, })
  }
  let res = []
  for p in ps {
    match query(p) {
      Some(p) => res.push(p)
      None => ()
    }
  }
  res
}

///|
/// [add_packages st ps]
fn add_packages(st : LpState, ps : Array[String]) -> Unit raise {
  let add_package = (p : @sysinit.RocqPackage) => {
    add_q_include(st, p.dir, p.logpath)
  }
  for p in rocq_package_resolve(ps) {
    add_package(p)
  }
}

///|
/// [findlib_init dirs]
fn findlib_init(dirs : Array[String]) -> Unit {
  let env_ocamlpath = match @env.get_env_var("OCAMLPATH") {
    Some(p) => [p]
    None => []
  }
  let env_ocamlpath = [..dirs, ..env_ocamlpath]
  let ocamlpathsep = ":"
  let env_ocamlpath = env_ocamlpath.join(ocamlpathsep)
  findlib_init_path(env_ocamlpath~)
  static_libs_cache.val = None
}

///|
/// [CWarnings.warn_ignored_coqlib]
let warn_ignored_coqlib : @lib.WarnMsg[Unit] = cw_create_shared(
  name="boot-ignored-coqlib",
  category=@lib.CoreCategories::fragile(),
  _ => @lib.str(@boot.ignored_coqlib_msg),
)

///|
/// [init ~make_separator_hack args] ([init] is reserved)
fn common_init(
  make_separator_hack~ : Bool,
  args : Args,
) -> (@boot.MaybeEnv, CState) raise {
  if !@boot.coq_config.has_natdynlink {
    set_dyndep("no")
  }
  let loadpath = LpState::make(worker=args.worker, boot=args.boot)
  set_write_vos(args.vos)
  set_noglob(args.noglob)
  // Add to the findlib search path, common with sysinit/coqinit
  let ml_path = args.ml_path
  let rocqenv = @boot.Env::maybe_init(boot=args.boot, coqlib=args.coqlib, warn_ignored_coqlib=() => {
    warn_ignored_coqlib.warn(())
  })
  let ml_path = match rocqenv {
    Boot => ml_path
    Env(env) => [..ml_path, env.runtimelib().relative("..").to_string()]
  }
  findlib_init(ml_path)
  add_packages(loadpath, args.packages)
  args.vo_path.each(x => add_include(loadpath, x))
  set_dyndep(args.dyndep)
  (
    rocqenv,
    { vaccu: empty_vaccu(), loadpath, separator_hack: make_separator_hack, },
  )
}
