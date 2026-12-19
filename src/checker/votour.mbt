// Port of checker/votour.ml (`rocq votour`): a guided tour of a compiled
// library file, for low-level debugging.
//
// Upstream walks the raw OCaml Marshal representation of each segment
// (blocks, tags, immediate integers, strings), named after the type
// descriptions of values.ml, with sizes in words. In this port the
// segments are VoCodec-encoded (PORTING.md, "Compiled libraries (.vo)"),
// whose bytes are not self-describing, so the tour is over the port's own
// segment format instead, with the same commands and screens:
// - the file: its format version and its segments (name, position, size
//   in bytes, MD5), as upstream's segment list;
// - a segment: its string table, its side tables (name and size; the
//   [constr] table holds the term DAG) and its body;
// - the body of the known segments ("summary", "library", "opaques") is
//   decoded with their types (decoding also validates it, see
//   check_library.mbt) and shown as a tree of named fields: the library
//   name, dependencies and digests, the compiled module with its
//   structure fields (constants with their type, body and universes,
//   inductive blocks with their packets and constructors, modules, module
//   types, rewrite rules), the universes, the retroknowledge, the library
//   objects (as one node each: their contents are private to vernac), and
//   the opaque proofs. Terms are leaves printed with [Constr.debug_print]
//   (shortened). An unknown segment shows its raw layout only.
// Sizes are the number of bytes of the VoCodec encoding of each node
// (upstream: words of the OCaml representation); [s] sorts the children by
// size, as upstream. The [l] command ("treat current node as a list") has
// no meaning without the raw representation: it redisplays the node.
// As upstream, the header and the segment summaries are read directly
// (in the order of the file: by name, as [ObjFile.close_out] writes them),
// without checking the magic and version numbers (the version printed is
// the file's), and a segment is toured without checking its digest; a
// summary that lies past the end of the file is [End_of_file].
// Deviations: the tour reads the standard input with @sysio.read_line;
// the entry point is [votour_main(args)], whose arguments are handled as
// [Arg.parse] does (see [votour_main]).

///|
/// A node of the tour: a description, the size of its encoding and its
/// children (computed on demand).
priv struct VtNode {
  name : String
  details : String
  size : Int32
  children : () -> Array[VtNode]
}

///|
fn vt_leaf(name : String, details : String, size : Int32) -> VtNode {
  { name, details, size, children: () => [], }
}

///|
fn[T : @clib.VoCodec] vt_size(x : T) -> Int32 {
  @clib.vo_to_bytes(x).length()
}

///|
let vt_max_string_length = 1024

///|
/// [String.escaped (String.sub s 0 (min max_string_length (String.length
/// s)))]: on the bytes of the UTF-8 encoding of [s] (OCaml strings are byte
/// strings), so the shortening may cut a character, whose bytes are then
/// escaped as the other non-ASCII bytes ([\ddd]).
fn vt_escaped(s : String) -> String {
  let b = @utf8.encode(s)
  let len = if b.length() < vt_max_string_length {
    b.length()
  } else {
    vt_max_string_length
  }
  let sb = StringBuilder()
  for i in 0..<len {
    let c = b[i].to_int()
    if c == 0x22 {
      sb.write_string("\\\"")
    } else if c == 0x5C {
      sb.write_string("\\\\")
    } else if c == 0x0A {
      sb.write_string("\\n")
    } else if c == 0x09 {
      sb.write_string("\\t")
    } else if c == 0x0D {
      sb.write_string("\\r")
    } else if c == 0x08 {
      sb.write_string("\\b")
    } else if c >= 0x20 && c <= 0x7E {
      sb.write_char(c.unsafe_to_char())
    } else {
      sb.write_char('\\')
      sb.write_char((0x30 + c / 100).unsafe_to_char())
      sb.write_char((0x30 + c / 10 % 10).unsafe_to_char())
      sb.write_char((0x30 + c % 10).unsafe_to_char())
    }
  }
  sb.to_string()
}

///|
fn vt_constr(name : String, c : @kernel.Constr) -> VtNode {
  let s = @lib.string_of_ppcmds(c.debug_print())
  let s = s.replace_all(old="\n", new=" ")
  let s = if s.length() > 80 {
    s.unsafe_substring(start=0, end=77) + "..."
  } else {
    s
  }
  vt_leaf(name, " [" + s + "]", vt_size(c))
}

///|
fn vt_string(name : String, s : String) -> VtNode {
  vt_leaf(name, " [" + vt_escaped(s) + "]", vt_size(s))
}

///|
fn vt_dirpath(name : String, d : @kernel.DirPath) -> VtNode {
  vt_leaf(name, " [" + d.to_string_ocaml() + "]", vt_size(d))
}

///|
fn vt_deps(deps : Array[(@kernel.DirPath, @kernel.VoDigest)]) -> VtNode {
  {
    name: "deps",
    details: "",
    size: vt_size(deps),
    children: () => {
      deps.map(d => {
        let Dvo_or_vi(h) = d.1
        vt_leaf(
          "dep",
          " [" + d.0.to_string_ocaml() + ", " + h + "]",
          vt_size(d),
        )
      })
    },
  }
}

///|
fn vt_constant(lab : String, cb : @kernel.ConstantBody) -> VtNode {
  let body_kind = match cb.const_body {
    Undef(_) => "Undef"
    Def(_) => "Def"
    OpaqueDef(_) => "OpaqueDef"
    Primitive(_) => "Primitive"
    Symbol(_) => "Symbol"
  }
  {
    name: "constant",
    details: " [" + lab + ", " + body_kind + "]",
    size: vt_size(cb),
    children: () => {
      let res = [vt_constr("const_type", cb.const_type)]
      match cb.const_body {
        Def(c) => res.push(vt_constr("const_body", c))
        OpaqueDef(o) =>
          match o.repr {
            Here(Some(c), _) => res.push(vt_constr("const_body (opaque)", c))
            Here(None, _) | Delayed(_, _) =>
              res.push(vt_leaf("const_body (opaque)", " [none]", 1))
            Indirect(substs) =>
              res.push(
                vt_leaf(
                  "const_body (opaque)",
                  " [indirect, \{substs.length()} substitution(s)]",
                  1,
                ),
              )
          }
        _ => ()
      }
      let univs = match cb.const_universes {
        Monomorphic => "Monomorphic"
        Polymorphic(a) => {
          let (q, u) = a.size()
          "Polymorphic (\{q} qualities, \{u} universes)"
        }
      }
      res.push(
        vt_leaf(
          "const_universes",
          " [" + univs + "]",
          vt_size(cb.const_universes),
        ),
      )
      res.push(
        vt_leaf("const_typing_flags", "", vt_size(cb.const_typing_flags)),
      )
      res
    },
  }
}

///|
fn vt_inductive(lab : String, mib : @kernel.MutualInductiveBody) -> VtNode {
  {
    name: "inductive",
    details: " [" + lab + ", \{mib.mind_packets.length()} packets]",
    size: vt_size(mib),
    children: () => {
      let res = mib.mind_packets.map(p => {
        name: "packet",
        details: " [" + p.mind_typename + "]",
        size: vt_size(p),
        children: () => {
          let res = [vt_constr("mind_user_arity", p.mind_user_arity)]
          for i, c in p.mind_user_lc {
            res.push(vt_constr("constructor " + p.mind_consnames[i], c))
          }
          res
        },
      })
      res.push(vt_leaf("mind_params_ctxt", "", vt_size(mib.mind_params_ctxt)))
      res
    },
  }
}

///|
fn vt_signature(name : String, sign : @kernel.ModuleSignature) -> VtNode {
  match sign {
    MoreFunctor(mbid, mtb, body) =>
      {
        name,
        details: " [functor " + @debug.to_string(mbid) + "]",
        size: vt_size(sign),
        children: () => [vt_module("argument", mtb), vt_signature("body", body)],
      }
    NoFunctor(struc) =>
      {
        name,
        details: " [\{struc.length()} fields]",
        size: vt_size(sign),
        children: () => struc.map(f => vt_field(f.0, f.1)),
      }
  }
}

///|
fn vt_field(lab : String, f : @kernel.StructureFieldBody) -> VtNode {
  match f {
    SFBconst(cb) => vt_constant(lab, cb)
    SFBmind(mib) => vt_inductive(lab, mib)
    SFBrules(rrb) =>
      vt_leaf(
        "rules",
        " [" + lab + ", \{rrb.rewrules_rules.length()} rules]",
        vt_size(rrb),
      )
    SFBmodule(mb) => vt_module("module " + lab, mb)
    SFBmodtype(mb) => vt_module("module type " + lab, mb)
  }
}

///|
fn vt_module(name : String, mb : @kernel.GenericModuleBody) -> VtNode {
  {
    name,
    details: "",
    size: vt_size(mb),
    children: () => {
      let res = [vt_signature("mod_type", @kernel.mod_type(mb))]
      match mb.mod_expr {
        ModBodyVal(Struct(_, struc)) =>
          res.push(vt_signature("mod_expr (struct)", NoFunctor(struc)))
        ModBodyVal(Algebraic(e)) =>
          res.push(vt_leaf("mod_expr (algebraic)", "", vt_size(e)))
        ModBodyVal(Abstract) => res.push(vt_leaf("mod_expr", " [Abstract]", 1))
        ModBodyVal(FullStruct) =>
          res.push(vt_leaf("mod_expr", " [FullStruct]", 1))
        ModTypeNul => ()
      }
      res.push(vt_leaf("mod_delta", "", vt_size(mb.mod_delta)))
      res
    },
  }
}

///|
fn vt_compiled(lib : @kernel.CompiledLibrary) -> VtNode {
  {
    name: "md_compiled",
    details: "",
    size: vt_size(lib),
    children: () => {
      let ((qs, ecs), univs) = @kernel.univs_of_library(lib)
      [
        vt_dirpath("comp_name", @kernel.dirpath_of_library(lib)),
        vt_module("comp_mod", @kernel.module_of_library(lib)),
        vt_deps(@kernel.deps_of_library(lib)),
        vt_leaf(
          "comp_univs",
          " [\{univs.levels.length()} levels, \{univs.constraints.length()} constraints, \{qs.length()} qualities, \{ecs.length()} elimination constraints]",
          vt_size(univs),
        ),
        vt_leaf(
          "comp_retro",
          " [\{@kernel.retroknowledge_of_library(lib).length()} registrations]",
          vt_size(@kernel.retroknowledge_of_library(lib)),
        ),
      ]
    },
  }
}

///|
/// The body of a known segment, decoded; [None] for an unknown segment.
fn vt_body(name : String, data : Bytes) -> VtNode? raise {
  match name {
    "summary" => {
      let sd : @vernac.LibrarySummaryDisk = @clib.vo_of_bytes(data)
      Some({
        name: "summary_disk",
        details: "",
        size: vt_size(sd),
        children: () => {
          [
            vt_dirpath("md_name", sd.md_name),
            vt_deps(sd.md_deps),
            vt_string("md_ocaml", sd.md_ocaml),
            vt_leaf("md_info", "", vt_size(sd.md_info)),
          ]
        },
      })
    }
    "library" => {
      let md : @vernac.LibraryDisk = @clib.vo_of_bytes(data)
      Some({
        name: "library_disk",
        details: "",
        size: vt_size(md),
        children: () => {
          [
            vt_compiled(md.md_compiled),
            vt_leaf("md_syntax_objects", "", vt_size(md.md_syntax_objects)),
            vt_leaf("md_objects", "", vt_size(md.md_objects)),
          ]
        },
      })
    }
    "opaques" => {
      let t : Array[((@kernel.Constr, @kernel.DelayedUniverses), Bool)?] = @clib.vo_of_bytes(
        data,
      )
      Some({
        name: "opaques",
        details: " [\{t.length()} proofs]",
        size: vt_size(t),
        children: () => {
          t.mapi((i, e) => {
            match e {
              None => vt_leaf("proof \{i}", " [none]", 1)
              Some(((c, u), unchecked)) =>
                {
                  name: "proof \{i}",
                  details: if unchecked {
                    " [unchecked]"
                  } else {
                    ""
                  },
                  size: vt_size(e),
                  children: () => {
                    [vt_constr("body", c), vt_leaf("universes", "", vt_size(u))]
                  },
                }
            }
          })
        },
      })
    }
    _ => None
  }
}

///|
/// The raw layout of a segment: its string table, side tables and body.
fn vt_segment(name : String, data : Bytes) -> VtNode raise {
  let r = VtRaw::new(data)
  let strings = r.strings
  let tables = r.tables
  let body = vt_body(name, data) catch {
    @clib.VoDecodeError(msg) =>
      Some(vt_leaf("body", " [does not decode: " + msg + "]", r.body_size))
    e => raise e
  }
  {
    name: "segment",
    details: " [" + name + "]",
    size: data.length(),
    children: () => {
      let res = [
        {
          name: "string table",
          details: " [\{strings.length()} strings]",
          size: r.strings_size,
          children: () => strings.map(s => vt_string("string", s)),
        },
        {
          name: "side tables",
          details: " [\{tables.length()} tables]",
          size: r.tables_size,
          children: () => {
            tables.map(t => vt_leaf("table", " [" + t.0 + "]", t.1))
          },
        },
      ]
      match body {
        Some(b) => res.push(b)
        None => res.push(vt_leaf("body", "", r.body_size))
      }
      res
    },
  }
}

///|
/// The layout of a segment written by [VoWriter::contents] (src/clib/
/// vo_codec.mbt): the string table, the side tables, the body.
priv struct VtRaw {
  strings : Array[String]
  strings_size : Int32
  tables : Array[(String, Int32)]
  tables_size : Int32
  body_size : Int32
}

///|
fn VtRaw::new(data : Bytes) -> VtRaw raise {
  let mut pos = 0
  let uvarint = () => {
    let mut res = 0
    let mut shift = 0
    while true {
      guard pos < data.length() && shift <= 28 else {
        raise @clib.VoDecodeError("premature end of segment")
      }
      let b = data[pos].to_int()
      pos += 1
      res = res | ((b & 0x7F) << shift)
      if b < 0x80 {
        break
      }
      shift += 7
    }
    res
  }
  let string = () => {
    let n = uvarint()
    guard n >= 0 && n <= data.length() - pos else {
      raise @clib.VoDecodeError("bad string length")
    }
    let sb = StringBuilder()
    for _ in 0..<n {
      let c = uvarint()
      guard c >= 0 && c <= 0x10FFFF && !(c >= 0xD800 && c <= 0xDFFF) else {
        raise @clib.VoDecodeError("bad character")
      }
      sb.write_char(c.unsafe_to_char())
    }
    sb.to_string()
  }
  let ns = uvarint()
  guard ns >= 0 && ns <= data.length() else {
    raise @clib.VoDecodeError("bad string table")
  }
  let strings = []
  for _ in 0..<ns {
    strings.push(string())
  }
  let strings_size = pos
  let nt = uvarint()
  guard nt >= 0 && nt <= data.length() else {
    raise @clib.VoDecodeError("bad table list")
  }
  let tables = []
  for _ in 0..<nt {
    let name = string()
    let len = uvarint()
    guard len >= 0 && len <= data.length() - pos else {
      raise @clib.VoDecodeError("premature end of segment")
    }
    tables.push((name, len))
    pos += len
  }
  {
    strings,
    strings_size,
    tables,
    tables_size: pos - strings_size,
    body_size: data.length() - pos,
  }
}

// ---------------------------------------------------------------------------
// The interaction (upstream's [Visit] functor)

///|
priv enum VtCommand {
  CmdParent
  CmdChild(Int32)
  CmdSort
  CmdList
  CmdHelp
  CmdExit
}

///|
fn vt_help() -> Unit {
  @sysio.print_string(
    "Help\n<n>\tenter the <n>-th child\nu\tgo up 1 level\ns\tsort\nl\ttreat current node as a list\nx\texit\n\n",
  )
  @sysio.flush_stdout()
}

///|
fn[T] vt_quit() -> T {
  @sysio.print_string("\nGoodbye!\n")
  @sysio.flush_stdout()
  @boot.exit(0)
}

///|
/// OCaml's [int_of_string] ([caml_int_of_string]): an optional sign, the
/// prefixes [0x], [0o], [0b] (and [0u]) of the unsigned syntaxes,
/// underscores after the first digit; 63-bit integers (the unsigned
/// syntaxes wrap around). [None] for [Failure "int_of_string"].
fn vt_int_of_string(s : String) -> Int64? {
  let n = s.length()
  let mut i = 0
  let mut neg = false
  if i < n && (s[i] == '-' || s[i] == '+') {
    neg = s[i] == '-'
    i += 1
  }
  let mut base = 10L
  let mut signed = true
  if i + 1 < n && s[i] == '0' {
    match s[i + 1] {
      'x' | 'X' => {
        base = 16
        signed = false
        i += 2
      }
      'o' | 'O' => {
        base = 8
        signed = false
        i += 2
      }
      'b' | 'B' => {
        base = 2
        signed = false
        i += 2
      }
      'u' | 'U' => {
        signed = false
        i += 2
      }
      _ => ()
    }
  }
  let digit = (c : Int32) => {
    let d = if c >= '0' && c <= '9' {
      c - '0'
    } else if c >= 'a' && c <= 'f' {
      c - 'a' + 10
    } else if c >= 'A' && c <= 'F' {
      c - 'A' + 10
    } else {
      99
    }
    if d.to_int64() < base {
      Some(d.to_int64())
    } else {
      None
    }
  }
  guard i < n && digit(s[i].to_int()) is Some(_) else { None }
  let max_int = 0x3FFFFFFFFFFFFFFFL // 2^62 - 1
  let mut res = 0L
  while i < n {
    if s[i] == '_' {
      i += 1
      continue
    }
    guard digit(s[i].to_int()) is Some(d) else { return None }
    // at most 2^63 - 1 (the 63-bit unsigned range)
    if res > (2L * max_int + 1L - d) / base {
      return None
    }
    res = res * base + d
    i += 1
  }
  if signed && res > (if neg { max_int + 1L } else { max_int }) {
    return None
  }
  // negate, then wrap around to 63 bits
  let res = if neg { -res } else { res }
  Some(res << 1 >> 1)
}

///|
fn vt_read_num(max : Int32) -> VtCommand {
  while true {
    @sysio.print_string("# ")
    let l = match @sysio.read_line() {
      Some(l) => l
      None => vt_quit()
    }
    match l {
      "u" => return CmdParent
      "s" => return CmdSort
      "x" => return CmdExit
      "h" => return CmdHelp
      "l" => return CmdList
      _ =>
        match vt_int_of_string(l) {
          Some(v) =>
            if v < 0L || v >= max.to_int64() {
              @sysio.print_string(
                "Out-of-range input! (only \{max} children)\n",
              )
            } else {
              return CmdChild(v.to_int())
            }
          None => @sysio.print_string("Unrecognized input! Input h for help\n")
        }
    }
  }
  CmdExit
}

///|
fn vt_node_info(n : VtNode) -> String {
  n.name + n.details + " (size " + n.size.to_string() + "b)"
}

///|
/// [print_state v o pos children]
fn vt_print_state(
  stk : Array[(VtNode, Array[Int32])],
  node : VtNode,
  pos : Array[Int32],
  children : Array[(Int32, VtNode)],
) -> Unit {
  let sb = StringBuilder()
  sb.write_string(
    "\nDepth \{stk.length()} Pos " +
    pos.map(i => i.to_string()).join(".") +
    " Context " +
    stk.map(x => x.0.name).join("/") +
    "\n",
  )
  sb.write_string("-------------\n")
  let nchild = children.length()
  sb.write_string(
    "Here: " +
    vt_node_info(node) +
    ", \{nchild} child" +
    (if nchild == 0 { "" } else { "ren:" }) +
    "\n",
  )
  for c in children {
    sb.write_string("  \{c.0}: " + vt_node_info(c.1) + "\n")
  }
  sb.write_string("-------------\n")
  @sysio.print_string(sb.to_string())
}

///|
/// [visit v o pos]: the loop of the tour of a segment; returns when the
/// user goes up from its root.
fn vt_visit(root : VtNode) -> Unit {
  let stk : Array[(VtNode, Array[Int32])] = []
  let mut node = root
  let mut pos : Array[Int32] = []
  let mut children = (node.children)().mapi((i, c) => (i, c))
  vt_print_state(stk, node, pos, children)
  while true {
    match vt_read_num(children.length()) {
      CmdParent =>
        match stk.pop() {
          None => return
          Some((n, p)) => {
            node = n
            pos = p
            children = (node.children)().mapi((i, c) => (i, c))
            vt_print_state(stk, node, pos, children)
          }
        }
      CmdChild(i) => {
        stk.push((node, pos))
        node = children[i].1
        pos = pos + [i]
        children = (node.children)().mapi((i, c) => (i, c))
        vt_print_state(stk, node, pos, children)
      }
      CmdSort => {
        let sorted = children.copy()
        sorted.sort_by((a, b) => a.1.size.compare(b.1.size))
        vt_print_state(stk, node, pos, sorted)
      }
      CmdList => vt_print_state(stk, node, pos, children)
      CmdHelp => vt_help()
      CmdExit => vt_quit()
    }
  }
}

///|
/// [End_of_file] of upstream's reading of the segment summaries.
priv suberror VtEndOfFile

///|
impl Show for VtEndOfFile with fn output(_, logger) {
  logger.write_string("End_of_file")
}

///|
/// A segment summary ([ObjFile.segment] of votour.ml).
priv struct VtSegment {
  name : String
  pos : Int64
  len : Int64
  hash : String
}

///|
/// [ObjFile.parse_segments] of votour.ml: the magic number, the version and
/// the segment summaries, in the order of the file, read without checking
/// the magic and version numbers (upstream reads it so as to accept files
/// that [ObjFile.open_in] rejects).
fn vt_parse_segments(data : Bytes) -> (Int32, Int32, Array[VtSegment]) raise {
  let mut pos = 0L
  let input_byte = () => {
    guard pos >= 0L && pos < data.length().to_int64() else { raise VtEndOfFile }
    let b = data[pos.to_int()].to_int()
    pos += 1L
    b
  }
  let input_int32 = () => {
    let mut accu = 0
    for _ in 0..<4 {
      accu = (accu << 8) + input_byte()
    }
    accu
  }
  let input_int64 = () => {
    let mut accu = 0L
    for _ in 0..<8 {
      accu = (accu << 8) + input_byte().to_int64()
    }
    accu
  }
  let magic = input_int32()
  let version = input_int32()
  let summary_pos = input_int64()
  pos = summary_pos
  let nsum = input_int32()
  let seg = []
  let mut n = nsum
  while n != 0 {
    let nlen = input_int32()
    guard nlen >= 0 else { raise @clib.InvalidArgument("really_input_string") }
    let name = []
    for _ in 0..<nlen {
      name.push(input_byte().to_byte())
    }
    let spos = input_int64()
    let len = input_int64()
    // [Digest.input], printed with [Digest.to_hex]
    let hash = StringBuilder()
    for _ in 0..<16 {
      let b = input_byte()
      hash.write_char("0123456789abcdef"[b >> 4].unsafe_to_char())
      hash.write_char("0123456789abcdef"[b & 15].unsafe_to_char())
    }
    seg.push({
      name: @utf8.decode_lossy(Bytes::from_array(name)),
      pos: spos,
      len,
      hash: hash.to_string(),
    })
    n -= 1
  }
  (magic, version, seg)
}

///|
/// [visit_vo f]
fn vt_visit_vo(f : String) -> Unit raise {
  @sysio.print_string("\nWelcome to votour !\n")
  @sysio.print_string("Enjoy your guided tour of a Rocq .vo or .vi file\n")
  @sysio.print_string("Object sizes are in bytes of the VoCodec encoding\n")
  @sysio.print_string("Input h for help\n\n")
  @sysio.flush_stdout()
  while true {
    let data = @fs.read_file_to_bytes(f) catch {
      @fs.IOError(msg) => raise @sysio.SysError(chk_io_message(f, msg))
    }
    let (_magic, version, segments) = vt_parse_segments(data)
    @sysio.print_string("File format: \{version}\n")
    @sysio.print_string(
      "The file has \{segments.length()} segments, choose the one to visit:\n",
    )
    for i, s in segments {
      @sysio.print_string(
        "  \{i}: \{s.name}, starting at byte \{s.pos} (size \{s.len}b, hash \{s.hash})\n",
      )
    }
    match vt_read_num(segments.length()) {
      CmdChild(i) => {
        let seg = segments[i]
        // (upstream reads the segment at its position, without checking
        // its digest)
        let size = data.length().to_int64()
        guard seg.pos >= 0L &&
          seg.pos <= size &&
          seg.len >= 0L &&
          seg.len <= size - seg.pos else {
          raise VtEndOfFile
        }
        let start = seg.pos.to_int()
        let bytes = data[start:start + seg.len.to_int()].to_owned()
        vt_visit(vt_segment(seg.name, bytes))
      }
      CmdParent | CmdSort | CmdList => ()
      CmdHelp => vt_help()
      CmdExit => vt_quit()
    }
  }
}

///|
/// The usage text of [Arg.parse [] visit_vo usage] (with the -help and
/// --help options that [Arg] adds).
let vt_usage : String = "votour: guided tour of a Rocq .vo or .vi file\nUsage: votour file.v[oi]\n  -help  Display this list of options\n  --help  Display this list of options\n"

///|
/// `rocq votour FILE...` (upstream: [Arg.parse [] visit_vo usage]): the
/// arguments are handled from left to right; [-help] / [--help] print the
/// usage and exit, any other argument starting with [-] is an unknown
/// option (usage on the standard error, exit code 2), the others are files
/// visited in turn. [prog] stands for [Sys.argv.(0)] (upstream: the path
/// of the votour executable).
pub fn votour_main(
  args : Array[String],
  prog~ : String = "votour",
) -> Unit raise {
  for a in args {
    if a == "-help" || a == "--help" {
      @sysio.print_string(vt_usage)
      @boot.exit(0)
    } else if a.length() >= 1 && a[0] == '-' {
      @sysio.flush_stdout()
      @sysio.prerr_string(prog + ": unknown option '" + a + "'.\n" + vt_usage)
      @boot.exit(2)
    } else {
      vt_visit_vo(a)
    }
  }
}
