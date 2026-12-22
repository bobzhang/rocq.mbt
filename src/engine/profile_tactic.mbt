// Port of engine/profile_tactic.ml: the Ltac profiler.
//
// Notes on the port:
// - Timing: OCaml measures the user+system CPU time of the process
//   ([Unix.times]); there is no portable CPU clock in MoonBit, so the
//   wall-clock time of [@env.now()] (milliseconds, converted to seconds) is
//   used instead. [System.get_time] / [fmt_time_difference] (named timers)
//   use the same clock.
// - The XML payload of the "ltacprof_results" feedback messages
//   ([Xml_datatype.xml]) is serialised to a string (the [Custom] feedback
//   content carries a string here) by a small private XML printer/parser.
// - [Stateid.is_valid ~doc id] is not available in this port: it is a hook
//   ([set_stateid_is_valid]), by default always true.
// - [Format.pp_get_margin] (default printing width) is 78.
// - Float printing ([string_of_float] / [float_of_string]) uses MoonBit's
//   [Double::to_string] and [@string.parse_double].

///|
let profile_ltac : Ref[Bool] = Ref(false)

///|
let profile_ltac_cutoff : Ref[Double] = Ref(2.0)

///|
/// Profile_tactic.set_profiling
pub fn set_profiling(b : Bool) -> Unit {
  profile_ltac.val = b
}

///|
/// Profile_tactic.get_profiling
pub fn get_profiling() -> Bool {
  profile_ltac.val
}

///|
fn get_profiling_cutoff() -> String {
  profile_ltac_cutoff.val.to_string()
}

///|
fn set_profiling_cutoff(s : String) -> Unit raise {
  profile_ltac_cutoff.val = @string.parse_double(s) catch {
    _ =>
      @lib.user_err(
        @lib.str("Ltac Profiling Cutoff must be interpretable as a float."),
      )
  }
}

///|
let encountered_invalid_stack_no_self : Ref[Bool] = Ref(false)

///|
let warn_invalid_stack_no_self : Ref[@lib.WarnMsg[Unit]?] = Ref(None)

///|
fn encounter_invalid_stack_no_self() -> Unit {
  if !encountered_invalid_stack_no_self.val {
    encountered_invalid_stack_no_self.val = true
    match warn_invalid_stack_no_self.val {
      Some(w) => w.warn(()) catch { _ => () }
      None => ()
    }
  }
}

// Tree data structure for profiling ---------------------------------------------------

///|
/// Profile_tactic.treenode ([local] is named [local_], [local] being
/// reserved in MoonBit): [total] is the time spent running the tactic
/// and its subtactics, [local] the time minus its subtactics (seconds),
/// [ncalls] the number of invocations, [max_total] the greatest running
/// time of a single invocation.
pub(all) struct TreeNode {
  name : String
  total : Double
  local_ : Double
  ncalls : Int32
  max_total : Double
  children : @sorted_map.SortedMap[String, TreeNode]
}

///|
fn empty_treenode(name : String) -> TreeNode {
  {
    name,
    total: 0.0,
    local_: 0.0,
    ncalls: 0,
    max_total: 0.0,
    children: @sorted_map.SortedMap::empty(),
  }
}

///|
let profile_root : String = "root"

///|
let profile_stack : Ref[@list.List[TreeNode]] = @library.Summary::local_ref(
  name="LtacProf-stack",
  @list.List([empty_treenode(profile_root)]),
)

///|
fn reset_profile_tmp() -> Unit {
  profile_stack.val = @list.List([empty_treenode(profile_root)])
}

// XML serialization -------------------------------------------------------------------

///|
/// Xml_datatype.xml
priv enum Xml {
  Element(String, Array[(String, String)], Array[Xml])
  PCData(String)
}

///|
fn xml_escape(s : String) -> String {
  let sb = StringBuilder()
  for c in s {
    match c {
      '&' => sb.write_string("&amp;")
      '<' => sb.write_string("&lt;")
      '>' => sb.write_string("&gt;")
      '"' => sb.write_string("&quot;")
      '\'' => sb.write_string("&apos;")
      c => sb.write_char(c)
    }
  }
  sb.to_string()
}

///|
fn xml_to_string(x : Xml) -> String {
  let sb = StringBuilder()
  fn go(x : Xml) -> Unit {
    match x {
      PCData(s) => sb.write_string(xml_escape(s))
      Element(tag, attrs, children) => {
        sb.write_string("<" + tag)
        for a in attrs {
          sb.write_string(" " + a.0 + "=\"" + xml_escape(a.1) + "\"")
        }
        if children.is_empty() {
          sb.write_string("/>")
        } else {
          sb.write_string(">")
          for c in children {
            go(c)
          }
          sb.write_string("</" + tag + ">")
        }
      }
    }
  }

  go(x)
  sb.to_string()
}

///|
priv suberror XmlParseError

///|
fn xml_unescape(s : String) -> String {
  s
  .replace_all(old="&lt;", new="<")
  .replace_all(old="&gt;", new=">")
  .replace_all(old="&quot;", new="\"")
  .replace_all(old="&apos;", new="'")
  .replace_all(old="&amp;", new="&")
}

///|
/// Parses the XML produced by [xml_to_string].
fn xml_of_string(s : String) -> Xml raise XmlParseError {
  let chars = s.to_array()
  let pos = Ref(0)
  let n = chars.length()
  fn skip_ws() -> Unit {
    while pos.val < n &&
          (
            chars[pos.val] == ' ' ||
            chars[pos.val] == '\n' ||
            chars[pos.val] == '\t' ||
            chars[pos.val] == '\r'
          ) {
      pos.val += 1
    }
  }

  fn expect(c : Char) -> Unit raise XmlParseError {
    if pos.val < n && chars[pos.val] == c {
      pos.val += 1
    } else {
      raise XmlParseError
    }
  }

  fn read_name() -> String raise XmlParseError {
    let sb = StringBuilder()
    while pos.val < n {
      let c = chars[pos.val]
      if c == ' ' || c == '>' || c == '/' || c == '=' || c == '\n' || c == '\t' {
        break
      }
      sb.write_char(c)
      pos.val += 1
    }
    let r = sb.to_string()
    if r == "" {
      raise XmlParseError
    }
    r
  }

  fn parse_elt() -> Xml raise XmlParseError {
    skip_ws()
    expect('<')
    let tag = read_name()
    let attrs = []
    while true {
      skip_ws()
      guard pos.val < n else { raise XmlParseError }
      if chars[pos.val] == '/' {
        pos.val += 1
        expect('>')
        return Element(tag, attrs, [])
      }
      if chars[pos.val] == '>' {
        pos.val += 1
        break
      }
      let k = read_name()
      skip_ws()
      expect('=')
      skip_ws()
      expect('"')
      let sb = StringBuilder()
      while pos.val < n && chars[pos.val] != '"' {
        sb.write_char(chars[pos.val])
        pos.val += 1
      }
      expect('"')
      attrs.push((k, xml_unescape(sb.to_string())))
    }
    let children = []
    while true {
      skip_ws()
      guard pos.val < n else { raise XmlParseError }
      if chars[pos.val] == '<' && pos.val + 1 < n && chars[pos.val + 1] == '/' {
        pos.val += 2
        let close = read_name()
        if close != tag {
          raise XmlParseError
        }
        skip_ws()
        expect('>')
        break
      } else if chars[pos.val] == '<' {
        children.push(parse_elt())
      } else {
        let sb = StringBuilder()
        while pos.val < n && chars[pos.val] != '<' {
          sb.write_char(chars[pos.val])
          pos.val += 1
        }
        children.push(PCData(xml_unescape(sb.to_string())))
      }
    }
    Element(tag, attrs, children)
  }

  parse_elt()
}

///|
fn of_ltacprof_tactic(name : String, t : TreeNode) -> Xml {
  guard name == t.name else { abort("of_ltacprof_tactic") }
  let children = t.children
    .iter()
    .map(p => of_ltacprof_tactic(p.0, p.1))
    .to_array()
  Element(
    "ltacprof_tactic",
    [
      ("name", name),
      ("total", t.total.to_string()),
      ("local", t.local_.to_string()),
      ("ncalls", t.ncalls.to_string()),
      ("max_total", t.max_total.to_string()),
    ],
    children,
  )
}

///|
fn of_ltacprof_results(t : TreeNode) -> Xml {
  guard t.name == profile_root else { abort("of_ltacprof_results") }
  let children = t.children
    .iter()
    .map(p => of_ltacprof_tactic(p.0, p.1))
    .to_array()
  Element("ltacprof", [("total_time", t.total.to_string())], children)
}

///|
fn to_ltacprof_tactic(
  m : @sorted_map.SortedMap[String, TreeNode],
  xml : Xml,
) -> @sorted_map.SortedMap[String, TreeNode] {
  match xml {
    Element(
      "ltacprof_tactic",
      [
        ("name", name),
        ("total", total),
        ("local", local_s),
        ("ncalls", ncalls),
        ("max_total", max_total),
      ],
      xs,
    ) => {
      let node : TreeNode = {
        name,
        total: @string.parse_double(total) catch {
          _ => abort("float_of_string")
        },
        local_: @string.parse_double(local_s) catch {
          _ => abort("float_of_string")
        },
        ncalls: @string.parse_int(ncalls) catch {
          _ => abort("int_of_string")
        },
        max_total: @string.parse_double(max_total) catch {
          _ => abort("float_of_string")
        },
        children: xs.fold(
          init=@sorted_map.SortedMap::empty(),
          to_ltacprof_tactic,
        ),
      }
      m.insert(name, node)
    }
    _ => abort("Anomaly: Malformed ltacprof_tactic XML.")
  }
}

///|
fn to_ltacprof_results(xml : Xml) -> TreeNode {
  match xml {
    Element("ltacprof", [("total_time", t)], xs) =>
      {
        name: profile_root,
        total: @string.parse_double(t) catch {
          _ => abort("float_of_string")
        },
        ncalls: 0,
        max_total: 0.0,
        local_: 0.0,
        children: xs.fold(
          init=@sorted_map.SortedMap::empty(),
          to_ltacprof_tactic,
        ),
      }
    _ => abort("Anomaly: Malformed ltacprof XML.")
  }
}

///|
/// Profile_tactic.feedback_results
pub fn feedback_results(results : TreeNode) -> Unit {
  @lib.Feedback::feedback(
    Custom(
      None,
      "ltacprof_results",
      xml_to_string(of_ltacprof_results(results)),
    ),
  )
}

// Pretty printing ---------------------------------------------------------------------

///|
/// [Printf.sprintf "%.<digits>f"]
fn format_fixed(x : Double, digits : Int32) -> String {
  let neg = x < 0.0
  let x = if neg { -x } else { x }
  let mut scale = 1L
  for _ in 0..<digits {
    scale = scale * 10L
  }
  let v = (x * scale.to_double()).round().to_int64()
  let ip = v / scale
  let fp = v % scale
  let fs = fp.to_string()
  let fs = String::make(digits - fs.length(), '0') + fs
  let s = if digits == 0 { ip.to_string() } else { ip.to_string() + "." + fs }
  if neg && v != 0L {
    "-" + s
  } else {
    s
  }
}

///|
fn format_sec(x : Double) -> String {
  format_fixed(x, 3) + "s"
}

///|
fn format_ratio(x : Double) -> String {
  format_fixed(100.0 * x, 1) + "%"
}

///|
fn padl(n : Int32, s : String) -> @lib.Pp {
  let k = n - @clib.Unicode::utf8_length(s)
  @lib.ws(if k > 0 { k } else { 0 }) + @lib.str(s)
}

///|
fn padr_with(c : Char, n : Int32, s : String) -> @lib.Pp {
  let ulength = @clib.Unicode::utf8_length(s)
  if n == ulength {
    @lib.str(s)
  } else if n < ulength {
    @lib.str(@clib.Unicode::utf8_sub(s, 0, n))
  } else {
    @lib.str(s) + @lib.str(String::make(n - ulength, c))
  }
}

///|
fn[A, B] list_map_is_last(f : (Bool, A) -> B, l : Array[A]) -> Array[B] {
  l.mapi((i, x) => f(i == l.length() - 1, x))
}

///|
fn repeat_str(n : Int32, s : String) -> String {
  let sb = StringBuilder()
  for _ in 0..<n {
    sb.write_string(s)
  }
  sb.to_string()
}

///|
let header_name : String = " tactic"

///|
let header_rest : String = "┴──────┴──────┴───────┴─────────┘"

///|
fn header(name_width : Int32) -> @lib.Pp {
  let header_name_width = @clib.Unicode::utf8_length(header_name)
  @lib.str(" tactic") +
  @lib.str(String::make(name_width - header_name_width, ' ')) +
  @lib.str("  local  total   calls       max") +
  @lib.fnl() +
  @lib.str(repeat_str(name_width, "─")) +
  @lib.str(header_rest) +
  @lib.fnl()
}

///|
/// Profile_tactic.Line.t
priv struct Line {
  prefix : String
  tac_name : String
  local_ : Double
  total : Double
  calls : Int32
  maxtime : Double
}

///|
fn Line::pr(name_width~ : Int32, l : Line) -> @lib.Pp {
  @lib.h(
    padr_with('-', name_width, l.prefix + l.tac_name + " ") +
    padl(7, format_ratio(l.local_)) +
    padl(7, format_ratio(l.total)) +
    padl(8, l.calls.to_string()) +
    padl(10, format_sec(l.maxtime)),
  )
}

///|
fn linearize_node(
  filter~ : (String, Double) -> Bool,
  all_total : Double,
  indent : String,
  prefix : String,
  se : (String, TreeNode),
) -> Array[Line] {
  let (s, e) = se
  let r : Array[Line] = [
    {
      prefix,
      tac_name: s,
      local_: e.local_ / all_total,
      total: e.total / all_total,
      calls: e.ncalls,
      maxtime: e.max_total,
    },
  ]
  r.append(linearize_table(filter~, all_total, indent, false, e.children))
  r
}

///|
fn linearize_table(
  filter~ : (String, Double) -> Bool,
  all_total : Double,
  indent : String,
  first_level : Bool,
  table : @sorted_map.SortedMap[String, TreeNode],
) -> Array[Line] {
  // M.fold builds the list in reverse key order
  let ls : Array[(String, TreeNode)] = []
  for _, n in table {
    if filter(n.name, n.total) {
      ls.push((n.name, n))
    }
  }
  ls.rev_in_place()
  match ls {
    [(s, n)] if !first_level =>
      linearize_node(filter~, all_total, indent, indent + "└", (s, n))
    _ => {
      // List.sort is stable
      ls.sort_by((a, b) => b.1.total.compare(a.1.total))
      let iter = (is_last : Bool, sn : (String, TreeNode)) => {
        let sep0 = if first_level {
          ""
        } else if is_last {
          "  "
        } else {
          " │"
        }
        let sep1 = if first_level {
          "─"
        } else if is_last {
          " └─"
        } else {
          " ├─"
        }
        linearize_node(filter~, all_total, indent + sep0, indent + sep1, sn)
      }
      let r = []
      for x in list_map_is_last(iter, ls) {
        r.append(x)
      }
      r
    }
  }
}

///|
let get_printing_width_ref : Ref[() -> Int32] = Ref(() => 78)

///|
/// Profile_tactic.set_get_printing_width
pub fn set_get_printing_width(f : () -> Int32) -> Unit {
  get_printing_width_ref.val = f
}

///|
fn print_table(
  filter~ : (String, Double) -> Bool,
  all_total : Double,
  table : @sorted_map.SortedMap[String, TreeNode],
) -> @lib.Pp {
  let lines = linearize_table(filter~, all_total, "", true, table)
  let mut name_width = 0
  for l in lines {
    let w = @clib.Unicode::utf8_length(l.prefix + l.tac_name)
    if w > name_width {
      name_width = w
    }
  }
  let name_width = name_width + 1 // +1 for a space at the end
  // respect Printing Width unless it's so short that we can't print the
  // header correctly
  let header_rest_width = @clib.Unicode::utf8_length(header_rest)
  let header_name_width = @clib.Unicode::utf8_length(header_name)
  let w = (get_printing_width_ref.val)() - header_rest_width
  let name_width = if w < name_width { w } else { name_width }
  let name_width = if header_name_width > name_width {
    header_name_width
  } else {
    name_width
  }
  header(name_width) +
  @lib.prlist_with_sep(
    @lib.fnl,
    (l : Line) => Line::pr(name_width~, l),
    @list.List(lines),
  )
}

///|
fn profile_to_string(
  filter~ : (String) -> Bool,
  cutoff~ : Double,
  node : TreeNode,
) -> @lib.Pp {
  let tree = node.children
  let mut all_total = 0.0
  for _, n in node.children {
    all_total = n.total + all_total
  }
  let global : Ref[@sorted_map.SortedMap[String, TreeNode]] = Ref(
    @sorted_map.SortedMap::empty(),
  )
  let find_tactic = (tname : String) => {
    match global.val.get(tname) {
      Some(e) => e
      None => {
        let e = empty_treenode(tname)
        global.val = global.val.insert(tname, e)
        e
      }
    }
  }
  let sum_stats = (add_total : Bool, s1 : TreeNode, s2 : TreeNode) => {
    (
      {
        name: s1.name,
        total: if add_total {
          s1.total + s2.total
        } else {
          s1.total
        },
        local_: s1.local_ + s2.local_,
        ncalls: s1.ncalls + s2.ncalls,
        max_total: if add_total {
          if s1.max_total > s2.max_total {
            s1.max_total
          } else {
            s2.max_total
          }
        } else {
          s1.max_total
        },
        children: @sorted_map.SortedMap::empty(),
      } : TreeNode)
  }
  fn cumulate(table : @sorted_map.SortedMap[String, TreeNode]) -> Unit {
    for _, statistics in table {
      if filter(statistics.name) {
        let stats2 = find_tactic(statistics.name)
        global.val = global.val.insert(
          statistics.name,
          sum_stats(true, stats2, statistics),
        )
      }
      cumulate(statistics.children)
    }
  }

  cumulate(tree)
  let flat_tree = global.val
  let filter2 = (s : String, n : Double) => {
    filter(s) && (all_total <= 0.0 || n / all_total >= cutoff / 100.0)
  }
  @lib.h(@lib.str("total time: ") + padl(11, format_sec(all_total))) +
  @lib.fnl() +
  @lib.fnl() +
  print_table(filter=filter2, all_total, flat_tree) +
  @lib.fnl() +
  @lib.fnl() +
  print_table(filter=filter2, all_total, tree)
}

// Profiling code -----------------------------------------------------------------------

///|
fn get_child(name : String, node : TreeNode) -> TreeNode {
  match node.children.get(name) {
    Some(n) => n
    None => empty_treenode(name)
  }
}

///|
/// The current time in seconds (wall clock, see the notes at the top).
fn profile_time() -> Double {
  @env.now().to_double() / 1000.0
}

///|
fn string_of_call(ck : @lib.Pp) -> String {
  let s = @lib.string_of_ppcmds(ck)
  let chars = s.to_array().map(c => if c == '\n' { ' ' } else { c })
  // cut at the first "(*"
  let mut stop = chars.length()
  for i in 0..<(chars.length() - 1) {
    if chars[i] == '(' && chars[i + 1] == '*' {
      stop = i
      break
    }
  }
  let is_ws = (c : Char) => {
    c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\u{0C}'
  }
  let mut b = 0
  while b < stop && is_ws(chars[b]) {
    b += 1
  }
  let mut e = stop
  while e > b && is_ws(chars[e - 1]) {
    e -= 1
  }
  String::from_array(chars[b:e])
}

///|
fn merge_sub_tree(
  name : String,
  tree : TreeNode,
  acc : @sorted_map.SortedMap[String, TreeNode],
) -> @sorted_map.SortedMap[String, TreeNode] {
  match acc.get(name) {
    Some(t) => {
      let mut children = t.children
      for k, v in tree.children {
        children = merge_sub_tree(k, v, children)
      }
      let t : TreeNode = {
        name,
        total: t.total + tree.total,
        ncalls: t.ncalls + tree.ncalls,
        local_: t.local_ + tree.local_,
        max_total: if t.max_total > tree.max_total {
          t.max_total
        } else {
          tree.max_total
        },
        children,
      }
      acc.insert(name, t)
    }
    None => acc.insert(name, tree)
  }
}

///|
fn merge_roots(
  disjoint~ : Bool = true,
  t1 : TreeNode,
  t2 : TreeNode,
) -> TreeNode {
  guard t1.name == t2.name else { abort("merge_roots") }
  let mut children = t1.children
  for k, v in t2.children {
    children = merge_sub_tree(k, v, children)
  }
  {
    name: t1.name,
    ncalls: t1.ncalls + t2.ncalls,
    local_: if disjoint {
      t1.local_ + t2.local_
    } else {
      t1.local_
    },
    total: if disjoint {
      t1.total + t2.total
    } else {
      t1.total
    },
    max_total: if disjoint {
      if t1.max_total > t2.max_total {
        t1.max_total
      } else {
        t2.max_total
      }
    } else {
      t1.max_total
    },
    children,
  }
}

///|
fn find_in_stack(
  what : String,
  acc : @list.List[TreeNode],
  l : @list.List[TreeNode],
) -> (@list.List[TreeNode], TreeNode, @list.List[TreeNode])? {
  match l {
    Empty => None
    More(x, tail=rest) =>
      if x.name == what {
        Some((acc, x, rest))
      } else {
        find_in_stack(what, acc.prepend(x), rest)
      }
  }
}

///|
fn exit_tactic(count_call~ : Bool, start_time : Double, name : String) -> Unit {
  let diff = profile_time() - start_time
  match profile_stack.val {
    Empty | More(_, tail=Empty) => {
      // oops, our stack is invalid
      encounter_invalid_stack_no_self()
      reset_profile_tmp()
    }
    More(node, tail=More(parent, tail=rest) as full_stack) => {
      if name != node.name {
        // oops, our stack is invalid
        abort(
          "Anomaly: Ltac Profiler encountered an invalid stack (wrong self node) likely due to backtracking into multi-success tactics.",
        )
      }
      let node = {
        ..node,
        total: node.total + diff,
        local_: node.local_ + diff,
        ncalls: node.ncalls + (if count_call { 1 } else { 0 }),
        max_total: if node.max_total > diff {
          node.max_total
        } else {
          diff
        },
      }
      // updating the stack
      let parent = match find_in_stack(node.name, @list.List([]), full_stack) {
        None => {
          // no rec-call, we graft the subtree
          let parent = {
            ..parent,
            local_: parent.local_ - diff,
            children: parent.children.insert(node.name, node),
          }
          profile_stack.val = rest.prepend(parent)
          parent
        }
        Some((to_update, self_, rest)) => {
          // we coalesce the rec-call and update the lower stack
          let self_ = merge_roots(disjoint=false, self_, node)
          let updated_stack = to_update.fold(init=rest.prepend(self_), (s, x) => {
            let hd = s.head().unwrap()
            s.prepend(
              match hd.children.get(x.name) {
                Some(y) => y
                None => x
              },
            )
          })
          profile_stack.val = updated_stack
          updated_stack.head().unwrap()
        }
      }
      // Calls are over, we reset the stack and send back data
      if rest.is_empty() && get_profiling() {
        guard parent.name == profile_root else { abort("exit_tactic") }
        encountered_invalid_stack_no_self.val = false
        reset_profile_tmp()
        feedback_results(parent)
      }
    }
  }
}

///|
/// [tcl_wrapfinally(before, tac, finally)] runs [before] before each
/// entry-point of [tac] and passes its result to [finally], which is run at
/// each exit-point of [tac], whether it succeeds or fails.
pub fn[A, B] tcl_wrapfinally(
  before : Tactic[A],
  tac : Tactic[B],
  finally_ : (A) -> Tactic[Unit],
) -> Tactic[B] {
  tcl_bind(before, v => {
    tcl_bind(tcl_case(tac), r => {
      match r {
        Err(e) => tcl_bind(finally_(v), _ => tcl_zero(e))
        Ok((ret, tac2)) =>
          tcl_or(tcl_bind(finally_(v), _ => tcl_unit(ret)), e => {
            tcl_wrapfinally(before, tac2(e), finally_)
          })
      }
    })
  })
}

///|
/// Profile_tactic.do_profile_gen: profiles [tac] under the name computed
/// by [pp_call(call_trace)] (when profiling is on).
pub fn[A, B] do_profile_gen(
  pp_call : (A) -> @lib.Pp? raise,
  call_trace : A,
  count_call~ : Bool = true,
  tac : Tactic[B],
) -> Tactic[B] {
  // Early check of [is_profiling], to save the overhead of
  // [tcl_wrapfinally] when profiling is not set.
  tcl_bind(tcl_lift(NonLogical::make(() => profile_ltac.val)), b => {
    if !b {
      tac
    } else {
      tcl_wrapfinally(
        tcl_lift(
          NonLogical::make(() => {
            match (pp_call(call_trace), profile_stack.val) {
              (Some(c), More(parent, tail=rest)) => {
                let name = string_of_call(c)
                let node = get_child(name, parent)
                profile_stack.val = rest.prepend(parent).prepend(node)
                Some((name, profile_time()))
              }
              (Some(_), Empty) => abort("do_profile_gen")
              _ => None
            }
          }),
        ),
        tac,
        x => {
          match x {
            Some((name, start_time)) =>
              tcl_lift(
                NonLogical::make(() => {
                  exit_tactic(count_call~, start_time, name)
                }),
              )
            None => tcl_unit(())
          }
        },
      )
    }
  })
}

// Accumulation of data from workers --------------------------------------------------

///|
/// Profile_tactic.get_local_profiling_results
pub fn get_local_profiling_results() -> TreeNode {
  profile_stack.val.head().unwrap()
}

///|
/// Document data, keyed by (doc_id, state id).
let profile_data : Ref[@sorted_map.SortedMap[(Int32, Int32), TreeNode]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
let stateid_is_valid : Ref[(Int32, @lib.Stateid) -> Bool] = Ref((_, _) => true)

///|
/// Hook for [Stateid.is_valid ~doc id] (default: always valid).
pub fn set_stateid_is_valid(f : (Int32, @lib.Stateid) -> Bool) -> Unit {
  stateid_is_valid.val = f
}

///|
fn init_profile_tactic() -> Unit {
  @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Custom(_, "ltacprof_results", xml) => {
        let xml = xml_of_string(xml) catch {
          _ => abort("Anomaly: Malformed ltacprof XML.")
        }
        let results = to_ltacprof_results(xml)
        let key = (fb.doc_id, fb.span_id.to_int())
        let other_results = match profile_data.val.get(key) {
          Some(r) => r // Multi success can cause this
          None => empty_treenode(profile_root)
        }
        profile_data.val = profile_data.val.insert(
          key,
          merge_roots(results, other_results),
        )
      }
      _ => ()
    }
  })
  |> ignore
  warn_invalid_stack_no_self.val = Some(
    @lib.CWarnings::create(
      name="profile-invalid-stack-no-self",
      category=@lib.CoreCategories::ltac(),
      (_ : Unit) => {
        @lib.strbrk(
          "Ltac Profiler encountered an invalid stack (no self node). This can happen if you reset the profile during tactic execution.",
        )
      },
    ),
  )
  @library.declare_bool_option({
    optstage: Interp,
    optdepr: None,
    optkey: ["Ltac", "Profiling"],
    optread: get_profiling,
    optwrite: b => set_profiling(b),
  }) catch {
    _ => abort("declaring Ltac Profiling")
  }
  @library.declare_string_option({
    optstage: Interp,
    optdepr: None,
    optkey: ["Ltac", "Profiling", "Cutoff"],
    optread: get_profiling_cutoff,
    optwrite: set_profiling_cutoff,
  }) catch {
    _ => abort("declaring Ltac Profiling Cutoff")
  }
}

///|
/// Profile_tactic.reset_profile
pub fn reset_profile() -> Unit {
  encountered_invalid_stack_no_self.val = false
  reset_profile_tmp()
  profile_data.val = @sorted_map.SortedMap::empty()
}

// Named timers ------------------------------------------------------------------------

///|
let timer_data : Ref[@sorted_map.SortedMap[String, SystemTime]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
fn timer_name(name : String?) -> String {
  match name {
    Some(v) => v
    None => ""
  }
}

///|
/// Profile_tactic.restart_timer
pub fn restart_timer(name : String?) -> Unit {
  timer_data.val = timer_data.val.insert(timer_name(name), get_time())
}

///|
fn get_timer(name : String?) -> SystemTime {
  match timer_data.val.get(timer_name(name)) {
    Some(t) => t
    None => get_time()
  }
}

///|
/// Profile_tactic.finish_timing
pub fn finish_timing(prefix~ : String, name : String?) -> Unit {
  let tend = get_time()
  let tstart = get_timer(name)
  @lib.Feedback::msg_notice(
    @lib.str(prefix) +
    @lib.pr_opt(@lib.str, name) +
    @lib.str(" ran for ") +
    fmt_time_difference(tstart, tend),
  )
}

///|
fn print_results_filter(cutoff~ : Double?, filter~ : (String) -> Bool) -> Unit {
  let cutoff = match cutoff {
    Some(c) => c
    None => profile_ltac_cutoff.val
  }
  let mut data : @sorted_map.SortedMap[(Int32, Int32), TreeNode] = @sorted_map.SortedMap::empty()
  for k, v in profile_data.val {
    if (stateid_is_valid.val)(k.0, @lib.Stateid::of_int(k.1)) {
      data = data.insert(k, v)
    }
  }
  profile_data.val = data
  let mut results = empty_treenode(profile_root)
  for _, v in data {
    results = merge_roots(disjoint=true, v, results)
  }
  let results = merge_roots(results, profile_stack.val.last().unwrap())
  @lib.Feedback::msg_notice(profile_to_string(cutoff~, filter~, results))
}

///|
/// Profile_tactic.print_results
pub fn print_results(cutoff~ : Double?) -> Unit {
  print_results_filter(cutoff~, filter=_ => true)
}

///|
/// Profile_tactic.print_results_tactic: the results for the tactics whose
/// name starts with [tactic] (as a dot-separated prefix).
pub fn print_results_tactic(tactic : String) -> Unit {
  print_results_filter(cutoff=None, filter=s => {
    let s2 = s + "."
    let len = if 1 + s.length() < tactic.length() {
      1 + s.length()
    } else {
      tactic.length()
    }
    tactic == String::from_array(s2.to_array()[0:len])
  })
}

///|
/// Profile_tactic.do_print_results_at_close
pub fn do_print_results_at_close() -> Unit {
  if get_profiling() {
    print_results(cutoff=None)
  }
}
