// Port of tools/coqdep/lib/makefile.ml
//
// Deviations:
// - The [Format] printers ([pp] records, [pp_concat], [fprintf fmt "%a"])
//   build the line as a string, printed on [Format.std_formatter]
//   ([std_formatter_print], io.mbt) and flushed at the end (["%!"]); there
//   are no boxes or break hints in these formats, so the output is the
//   same.
// - [escape] works on the UTF-16 code units of the string (it only looks
//   at ASCII characters).

///|
/// [escape s]: Makefile's escaping rules are awful: $ is escaped by
/// doubling and other special characters are escaped by backslash prefixing
/// while backslashes themselves must be escaped only if part of a sequence
/// followed by a special character (i.e. in case of ambiguity with a use of
/// it as escaping character). Moreover (even if not crucial) it is
/// apparently not possible to directly escape ';' and leading '\t'.
fn escape(s : String) -> String {
  let s2 = StringBuilder::StringBuilder()
  let n = s.length()
  let is_alpha = (c : Int32) => (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z')
  for i in 0..<n {
    let c = s[i]
    if c == ' ' ||
      c == '#' ||
      c == ':' || // separators and comments
      c == '%' || // pattern
      c == '?' ||
      c == '[' ||
      c == ']' ||
      c == '*' || // expansion in filenames
      (i == 0 && c == '~' && (n == 1 || s[1] == '/' || is_alpha(s[1].to_int()))) { // homedir expansion
      let mut j = i - 1
      while j >= 0 && s[j] == '\\' {
        s2.write_char('\\') // escape all preceding '\'
        j = j - 1
      }
      s2.write_char('\\')
    }
    if c == '$' {
      s2.write_char('$')
    }
    s2.write_string(str_sub(s, i, 1))
  }
  s2.to_string()
}

///|
/// [dynlink]
priv enum Dynlink {
  Opt
  Byte
  Both
  No
  Variable
}

///|
let option_dynlink : Ref[Dynlink] = Ref(Both)

///|
/// [set_dyndep]
fn set_dyndep(s : String) -> Unit raise @lib.UserError {
  match s {
    "no" => option_dynlink.val = No
    "opt" => option_dynlink.val = Opt
    "byte" => option_dynlink.val = Byte
    "both" => option_dynlink.val = Both
    "var" => option_dynlink.val = Variable
    o => @lib.user_err(@lib.str("Incorrect -dyndep option: ") + @lib.str(o))
  }
}

///|
/// [mldep_to_make base]
fn mldep_to_make(base : String) -> Array[String] {
  match option_dynlink.val {
    No => []
    Byte => [base + ".cma"]
    Opt => [base + ".cmxs"]
    Both => [base + ".cma", base + ".cmxs"]
    Variable => [base + "$(DYNLIB)"]
  }
}

///|
/// [string_of_dep ~suffix dep]
fn string_of_dep(suffix~ : String, dep : Dep) -> Array[String] {
  match dep {
    Require(basename) => [escape(basename) + suffix]
    Ml(base) => mldep_to_make(escape(base))
    Other(s) => [escape(s)]
  }
}

///|
/// [pp_dependency_list ~suffix fmt deps] (as a string)
fn pp_dependency_list(suffix~ : String, deps : Array[Dep]) -> String {
  let all = []
  for dep in deps {
    all.append(string_of_dep(suffix~, dep))
  }
  all.join(" ")
}

///|
let option_noglob : Ref[Bool] = Ref(false)

///|
let option_write_vos : Ref[Bool] = Ref(false)

///|
/// [set_noglob glob]
fn set_noglob(glob : Bool) -> Unit {
  option_noglob.val = glob
}

///|
/// [set_write_vos vos]
fn set_write_vos(vos : Bool) -> Unit {
  option_write_vos.val = vos
}

///|
/// [declare_ml_to_file file decl]: transform "Declare ML %DECL" to a pair
/// of (meta, cmxs). Something very similar is in ML top.
fn declare_ml_to_file(
  file : String,
  decl : String,
) -> (Array[String], Array[String]) raise {
  let legacy_decl = decl.split(":").map(s => s.to_owned()).to_array()
  match legacy_decl {
    [package] => findlib_deep_resolve(file~, package~)
    [_cmxs, package] =>
      // rocq compile will warn
      findlib_deep_resolve(file~, package~)
    _ => @lib.user_err(@lib.str("Failed to resolve plugin: ") + @lib.str(decl))
  }
}

///|
/// [print_dep fmt { Dep_info.name; deps }]
fn print_dep(info : DepInfo) -> Unit raise {
  let name = info.name
  let vfile = name + ".v"
  let visited_ml = @hashset.HashSet::new()
  let expand_package_dep = (package : String) => {
    let (meta_file, strs) = declare_ml_to_file(vfile, package)
    let res : Array[Dep] = meta_file.map(f => Other(f))
    for str in strs {
      let plugin_file = @boot.Filename::chop_extension(str)
      if !visited_ml.contains(plugin_file) {
        visited_ml.insert(plugin_file)
        res.push(Ml(plugin_file))
      }
    }
    res
  }
  let deps = []
  for dep in info.deps {
    match dep {
      Ml(package) => deps.append(expand_package_dep(package))
      Other(_) | Require(_) => deps.push(dep)
    }
  }
  // [CList.sort_uniq Dep_info.Dep.compare]
  let deps = @sorted_set.SortedSet::from_array(deps).to_array()
  let ename = escape(name)
  let glob = if option_noglob.val { "" } else { ename + ".glob " }
  std_formatter_print(
    ename +
    ".vo " +
    glob +
    ename +
    ".v.beautified " +
    ename +
    ".required_vo: " +
    ename +
    ".v " +
    pp_dependency_list(suffix=".vo", deps) +
    "\n",
  )
  if option_write_vos.val {
    std_formatter_print(
      ename +
      ".vos " +
      ename +
      ".vok " +
      ename +
      ".required_vos: " +
      ename +
      ".v " +
      pp_dependency_list(suffix=".vos", deps) +
      "\n",
    )
  }
  std_formatter_flush()
}
