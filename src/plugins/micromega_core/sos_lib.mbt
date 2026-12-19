// Port of plugins/micromega/sos_lib.ml (+ sos_lib.mli): the HOL Light
// library code (John Harrison) used by the SOS procedure (sos.ml): list
// utilities, finite partial functions as Patricia trees, parser
// combinators, file utilities and iterative deepening.
//
// Deviations:
// - OCaml lists are [@list.List]s. Operators get names: [( |-> )] is
//   [fpf_update], [( |=> )] is [fpf_single], [( -- )] is [int_range],
//   [( >> )] is [parser_map], [( ++ )] is [parser_seq]. The parser
//   combinators ([parser_or], [( ++ )], [( >> )], [many], [possibly],
//   [some], [a], [atleast], [listof]) return the parser (a closure taking
//   the input) instead of taking the input as their last argument.
// - The polymorphic finite partial functions [('a, 'b) func] are
//   [Func[A, B]], with the same Patricia tree structure (so that their
//   iteration orders, observable in the SDP problems sent to CSDP and in
//   the certificates, are upstream's). Their keys must implement [SosKey]
//   (not in upstream): [sos_compare] is OCaml's polymorphic [compare] and
//   [sos_repr] describes the OCaml memory representation of the key, from
//   which [sos_hash] computes OCaml's [Hashtbl.hash] (caml_hash: MurmurHash3
//   mixing of at most 10 meaningful values among the first 100 values met
//   in a breadth-first traversal; strings are hashed on their UTF-8 bytes,
//   integers as OCaml's tagged 63-bit values). Instances: [Int], [String],
//   pairs, triples, [@list.List] and [Func] (monomials are keys of
//   polynomials). OCaml's polymorphic comparisons on other types ([mem],
//   [union], [subtract], [setify], [increasing]) also require [SosKey].
//   [graph] sorts the bindings of a function by keys only: upstream sorts
//   the pairs (key, value) with [compare], which never compares values as
//   the keys of a function are distinct.
// - [explode] splits a string into its characters (upstream: its bytes);
//   all the strings exploded by the SOS code (CSDP's output, numerals) are
//   ASCII.
// - OCaml's [Sys_error msg] is the suberror [SosSysError(msg)]. The file
//   operations (OCaml's [Filename.get_temp_dir_name], [Filename.temp_file],
//   [open_in]/[input_line], [open_out]/[output_string], [Sys.remove]) go
//   through the settable record [SosFileSystem] ([set_sos_file_system]),
//   since MoonBit has no direct file I/O here. The default one has no
//   files: its temporary directory is ["/tmp"] (OCaml: [$TMPDIR] or
//   ["/tmp"]) and every operation raises [SosSysError("NAME: No such file
//   or directory")] as upstream does when the file cannot be opened.
//   [sos_memory_file_system()] builds an in-memory one (temporary names
//   ["/tmp/" ^ prefix ^ 6 hexadecimal digits of a counter ^ suffix];
//   OCaml's are random). [temp_path] is therefore a function (upstream: a
//   value computed when the module is initialised).
// - [Noparse] is a private suberror; the parsers raise it through the
//   generic [Error] type.

///|
/// Not in upstream: the OCaml memory representation of a value, as seen
/// by [Hashtbl.hash] ([Imm(n)]: the immediate integer [n] (untagged);
/// [Str(s)]: a string; [Block(tag, fields)]: a block).
pub(all) enum SosRepr {
  Imm(Int64)
  Str(String)
  Block(Int32, Array[&SosHash])
}

///|
/// Not in upstream: the values that can be hashed as OCaml's
/// [Hashtbl.hash] does.
pub(open) trait SosHash {
  fn sos_repr(Self) -> SosRepr
}

///|
/// Not in upstream: the keys of [Func] (and the values compared by OCaml's
/// polymorphic comparisons): [sos_compare] is OCaml's [compare].
pub(open) trait SosKey: SosHash {
  fn sos_compare(Self, Self) -> Int32
}

///|
pub impl SosHash for Int32 with fn sos_repr(self) {
  Imm(self.to_int64())
}

///|
pub impl SosKey for Int32 with fn sos_compare(x, y) {
  x.compare(y)
}

///|
pub impl SosHash for String with fn sos_repr(self) {
  Str(self)
}

///|
pub impl SosKey for String with fn sos_compare(x, y) {
  @clib.CString::compare(x, y)
}

///|
pub impl[A : SosHash, B : SosHash] SosHash for (A, B) with fn sos_repr(self) {
  let (a, b) = self
  Block(0, [a, b])
}

///|
pub impl[A : SosKey, B : SosKey] SosKey for (A, B) with fn sos_compare(x, y) {
  let c = SosKey::sos_compare(x.0, y.0)
  if c != 0 {
    c
  } else {
    SosKey::sos_compare(x.1, y.1)
  }
}

///|
pub impl[A : SosHash, B : SosHash, C : SosHash] SosHash for (A, B, C) with fn sos_repr(
  self,
) {
  let (a, b, c) = self
  Block(0, [a, b, c])
}

///|
pub impl[A : SosKey, B : SosKey, C : SosKey] SosKey for (A, B, C) with fn sos_compare(
  x,
  y,
) {
  let c = SosKey::sos_compare(x.0, y.0)
  if c != 0 {
    return c
  }
  let c = SosKey::sos_compare(x.1, y.1)
  if c != 0 {
    return c
  }
  SosKey::sos_compare(x.2, y.2)
}

///|
pub impl[A : SosHash] SosHash for @list.List[A] with fn sos_repr(self) {
  match self {
    Empty => Imm(0L)
    More(h, tail~) => Block(0, [h, tail])
  }
}

///|
pub impl[A : SosKey] SosKey for @list.List[A] with fn sos_compare(x, y) {
  let mut x = x
  let mut y = y
  while true {
    match (x, y) {
      (Empty, Empty) => return 0
      (Empty, More(_, ..)) => return -1
      (More(_, ..), Empty) => return 1
      (More(h1, tail=t1), More(h2, tail=t2)) => {
        let c = SosKey::sos_compare(h1, h2)
        if c != 0 {
          return c
        }
        x = t1
        y = t2
      }
    }
  }
  0
}

///|
/// MurmurHash3's mixing step ([MIX] of runtime/hash.c)
fn sos_hash_mix(h : UInt32, d : UInt32) -> UInt32 {
  let mut d = d * 0xcc9e2d51U
  d = (d << 15) | (d >> 17)
  d = d * 0x1b873593U
  let mut h = h ^ d
  h = (h << 13) | (h >> 19)
  h * 5U + 0xe6546b64U
}

///|
/// [caml_hash_mix_intnat] (64-bit)
fn sos_hash_mix_intnat(h : UInt32, d : Int64) -> UInt32 {
  let n = ((d >> 32) ^ (d >> 63) ^ d).to_int().reinterpret_as_uint()
  sos_hash_mix(h, n)
}

///|
/// The UTF-8 bytes of a string (OCaml's representation of [s]).
fn sos_utf8_bytes(s : String) -> Array[Int32] {
  let bytes = []
  for c in s {
    let k = c.to_int()
    if k < 0x80 {
      bytes.push(k)
    } else if k < 0x800 {
      bytes.push(0xC0 | (k >> 6))
      bytes.push(0x80 | (k & 0x3F))
    } else if k < 0x10000 {
      bytes.push(0xE0 | (k >> 12))
      bytes.push(0x80 | ((k >> 6) & 0x3F))
      bytes.push(0x80 | (k & 0x3F))
    } else {
      bytes.push(0xF0 | (k >> 18))
      bytes.push(0x80 | ((k >> 12) & 0x3F))
      bytes.push(0x80 | ((k >> 6) & 0x3F))
      bytes.push(0x80 | (k & 0x3F))
    }
  }
  bytes
}

///|
/// [caml_hash_mix_string]
fn sos_hash_mix_string(h : UInt32, s : String) -> UInt32 {
  let b = sos_utf8_bytes(s)
  let len = b.length()
  let mut h = h
  let mut i = 0
  while i + 4 <= len {
    let w = b[i] | (b[i + 1] << 8) | (b[i + 2] << 16) | (b[i + 3] << 24)
    h = sos_hash_mix(h, w.reinterpret_as_uint())
    i += 4
  }
  let mut w = 0
  match len & 3 {
    3 => {
      w = b[i + 2] << 16
      w = w | (b[i + 1] << 8)
      w = w | b[i]
      h = sos_hash_mix(h, w.reinterpret_as_uint())
    }
    2 => {
      w = b[i + 1] << 8
      w = w | b[i]
      h = sos_hash_mix(h, w.reinterpret_as_uint())
    }
    1 => {
      w = b[i]
      h = sos_hash_mix(h, w.reinterpret_as_uint())
    }
    _ => ()
  }
  h ^ len.reinterpret_as_uint()
}

///|
/// OCaml's [Hashtbl.hash] ([caml_hash(10, 100, 0, x)], 64-bit runtime).
fn[K : SosHash] sos_hash(x : K) -> Int32 {
  let queue : Array[&SosHash] = [x]
  let sz = 100
  let mut rd = 0
  let mut num = 10
  let mut h = 0U
  while rd < queue.length() && num > 0 {
    let v = queue[rd]
    rd += 1
    match v.sos_repr() {
      Imm(n) => {
        h = sos_hash_mix_intnat(h, n * 2L + 1L)
        num -= 1
      }
      Str(s) => {
        h = sos_hash_mix_string(h, s)
        num -= 1
      }
      Block(tag, fields) => {
        // Cleanhd_hd(Hd_val(v)): size and tag
        h = sos_hash_mix(
          h,
          ((fields.length() << 10) | tag).reinterpret_as_uint(),
        )
        for f in fields {
          if queue.length() >= sz {
            break
          }
          queue.push(f)
        }
      }
    }
  }
  h = h ^ (h >> 16)
  h = h * 0x85ebca6bU
  h = h ^ (h >> 13)
  h = h * 0xc2b2ae35U
  h = h ^ (h >> 16)
  (h & 0x3FFFFFFFU).reinterpret_as_int()
}

// ---------------------------------------------------------------------------
// Comparisons that are reflexive on NaN and also short-circuiting.
// ---------------------------------------------------------------------------

///|
/// [( =? )]
fn[A : SosKey] sos_eq(x : A, y : A) -> Bool {
  SosKey::sos_compare(x, y) == 0
}

///|
/// [( <? )]
fn[A : SosKey] sos_lt(x : A, y : A) -> Bool {
  SosKey::sos_compare(x, y) < 0
}

///|
/// [( <=? )]
fn[A : SosKey] sos_le(x : A, y : A) -> Bool {
  SosKey::sos_compare(x, y) <= 0
}

///|
/// [( >? )]
fn[A : SosKey] sos_gt(x : A, y : A) -> Bool {
  SosKey::sos_compare(x, y) > 0
}

// ---------------------------------------------------------------------------
// OCaml's [List] functions used by the SOS code.
// ---------------------------------------------------------------------------

///|
/// [List.fold_right] (applies [f] to the last element first)
fn[A, B] lfold_right(
  f : (A, B) -> B raise?,
  l : @list.List[A],
  init : B,
) -> B raise? {
  let arr = l.to_array()
  let mut acc = init
  for i = arr.length() - 1; i >= 0; i = i - 1 {
    acc = f(arr[i], acc)
  }
  acc
}

///|
/// [List.fold_right2] ([Invalid_argument "List.fold_right2"] on lists of
/// different lengths)
fn[A, B, C] lfold_right2(
  f : (A, B, C) -> C raise?,
  l1 : @list.List[A],
  l2 : @list.List[B],
  init : C,
) -> C raise {
  let a1 = l1.to_array()
  let a2 = l2.to_array()
  if a1.length() != a2.length() {
    raise @clib.InvalidArgument("List.fold_right2")
  }
  let mut acc = init
  for i = a1.length() - 1; i >= 0; i = i - 1 {
    acc = f(a1[i], a2[i], acc)
  }
  acc
}

///|
/// [List.fold_left]
fn[A, B] lfold_left(
  f : (B, A) -> B raise?,
  init : B,
  l : @list.List[A],
) -> B raise? {
  let mut acc = init
  let mut l = l
  while l is More(h, tail~) {
    acc = f(acc, h)
    l = tail
  }
  acc
}

///|
/// [List.map] (applies [f] from left to right)
fn[A, B] lmap(f : (A) -> B raise?, l : @list.List[A]) -> @list.List[B] raise? {
  let out = []
  let mut l = l
  while l is More(h, tail~) {
    out.push(f(h))
    l = tail
  }
  @list.List(out)
}

///|
/// [List.map2] ([Invalid_argument "List.map2"] on lists of different
/// lengths)
fn[A, B, C] lmap2(
  f : (A, B) -> C raise?,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> @list.List[C] raise {
  let a1 = l1.to_array()
  let a2 = l2.to_array()
  if a1.length() != a2.length() {
    raise @clib.InvalidArgument("List.map2")
  }
  let out = []
  for i in 0..<a1.length() {
    out.push(f(a1[i], a2[i]))
  }
  @list.List(out)
}

///|
/// [List.combine]
fn[A, B] lcombine(
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> @list.List[(A, B)] raise @clib.InvalidArgument {
  if l1.length() != l2.length() {
    raise @clib.InvalidArgument("List.combine")
  }
  l1.zip(l2)
}

///|
/// [List.split]
fn[A, B] lsplit(l : @list.List[(A, B)]) -> (@list.List[A], @list.List[B]) {
  l.unzip()
}

///|
/// [List.nth] ([Failure "nth"] if the list is too short,
/// [Invalid_argument "List.nth"] on a negative index)
fn[A] lnth(l : @list.List[A], n : Int32) -> A raise {
  if n < 0 {
    raise @clib.InvalidArgument("List.nth")
  }
  match l.nth(n) {
    Some(x) => x
    None => raise Failure("nth")
  }
}

///|
/// [List.hd]
fn[A] lhd(l : @list.List[A]) -> A raise {
  match l {
    More(x, ..) => x
    Empty => raise Failure("hd")
  }
}

///|
/// [List.tl]
fn[A] ltl(l : @list.List[A]) -> @list.List[A] raise {
  match l {
    More(_, tail~) => tail
    Empty => raise Failure("tl")
  }
}

///|
/// [List.partition] (the elements satisfying [p], the others)
fn[A] lpartition(
  p : (A) -> Bool raise?,
  l : @list.List[A],
) -> (@list.List[A], @list.List[A]) raise? {
  let yes = []
  let no = []
  let mut l = l
  while l is More(h, tail~) {
    if p(h) {
      yes.push(h)
    } else {
      no.push(h)
    }
    l = tail
  }
  (@list.List(yes), @list.List(no))
}

///|
/// [List.filter]
fn[A] lfilter(
  p : (A) -> Bool raise?,
  l : @list.List[A],
) -> @list.List[A] raise? {
  let yes = []
  let mut l = l
  while l is More(h, tail~) {
    if p(h) {
      yes.push(h)
    }
    l = tail
  }
  @list.List(yes)
}

///|
/// [( @ )]
fn[A] lappend(l1 : @list.List[A], l2 : @list.List[A]) -> @list.List[A] {
  l1.concat(l2)
}

///|
/// [List.assoc] (with OCaml's structural equality)
fn[A : SosKey, B] lassoc(
  x : A,
  l : @list.List[(A, B)],
) -> B raise @clib.NotFound {
  let mut l = l
  while l is More((a, b), tail~) {
    if sos_eq(a, x) {
      return b
    }
    l = tail
  }
  raise @clib.NotFound
}

///|
/// [List.length]
fn[A] llength(l : @list.List[A]) -> Int32 {
  l.length()
}

///|
/// [String.concat]
fn sos_string_concat(sep : String, l : @list.List[String]) -> String {
  let buf = StringBuilder()
  let mut first = true
  for s in l {
    if !first {
      buf.write_string(sep)
    }
    first = false
    buf.write_string(s)
  }
  buf.to_string()
}

// ---------------------------------------------------------------------------
// Combinators.
// ---------------------------------------------------------------------------

///|
/// [Sos_lib.o]
pub fn[A, B, C] o(f : (A) -> B raise?, g : (C) -> A raise?, x : C) -> B raise? {
  f(g(x))
}

// ---------------------------------------------------------------------------
// Various versions of list iteration.
// ---------------------------------------------------------------------------

///|
/// [Sos_lib.end_itlist]
pub fn[A] end_itlist(f : (A, A) -> A raise?, l : @list.List[A]) -> A raise {
  match l {
    Empty => raise Failure("end_itlist")
    More(x, tail=Empty) => x
    More(h, tail=t) => {
      let r = end_itlist(f, t)
      f(h, r)
    }
  }
}

// ---------------------------------------------------------------------------
// All pairs arising from applying a function over two lists.
// ---------------------------------------------------------------------------

///|
/// [Sos_lib.allpairs]
pub fn[A, B, C] allpairs(
  f : (A, B) -> C raise?,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> @list.List[C] raise? {
  match l1 {
    More(h1, tail=t1) => {
      let acc = allpairs(f, t1, l2)
      lfold_right((x, a) => @list.List::cons(f(h1, x), a), l2, acc)
    }
    Empty => @list.List([])
  }
}

// ---------------------------------------------------------------------------
// String operations (surely there is a better way...)
// ---------------------------------------------------------------------------

///|
/// [Sos_lib.implode]
pub fn implode(l : @list.List[String]) -> String {
  lfold_right((s, a) => s + a, l, "")
}

///|
/// [Sos_lib.explode] (see the header: characters rather than bytes)
pub fn explode(s : String) -> @list.List[String] {
  let out = []
  for c in s {
    out.push(c.to_string())
  }
  @list.List(out)
}

// ---------------------------------------------------------------------------
// Repetition of a function.
// ---------------------------------------------------------------------------

///|
/// [Sos_lib.funpow]
pub fn[A] funpow(n : Int32, f : (A) -> A raise?, x : A) -> A raise? {
  let mut n = n
  let mut x = x
  while n >= 1 {
    x = f(x)
    n -= 1
  }
  x
}

// ---------------------------------------------------------------------------
// Sequences.
// ---------------------------------------------------------------------------

///|
/// [Sos_lib.( -- )]: [m; m + 1; ...; n]
pub fn int_range(m : Int32, n : Int32) -> @list.List[Int32] {
  let mut l = @list.List([])
  if m > n {
    return l
  }
  // built from [n] down to [m], stopping at [m] (no wrap-around when [m] is
  // the [Int] min value)
  let mut k = n
  while true {
    l = @list.List::cons(k, l)
    if k == m {
      break
    }
    k -= 1
  }
  l
}

// ---------------------------------------------------------------------------
// Various useful list operations.
// ---------------------------------------------------------------------------

///|
/// [Sos_lib.tryfind]: the result of [f] on the first element on which it
/// does not raise [Failure]
pub fn[A, B] tryfind(f : (A) -> B raise, l : @list.List[A]) -> B raise {
  let mut l = l
  while true {
    match l {
      Empty => raise Failure("tryfind")
      More(h, tail=t) =>
        try f(h) catch {
          Failure(_) => l = t
          e => raise e
        } noraise {
          r => return r
        }
    }
  }
  abort("unreachable")
}

// ---------------------------------------------------------------------------
// "Set" operations on lists.
// ---------------------------------------------------------------------------

///|
/// [mem]
fn[A : SosKey] sos_mem(x : A, lis : @list.List[A]) -> Bool {
  lis.any(h => sos_eq(x, h))
}

///|
/// [insert]
fn[A : SosKey] sos_insert(x : A, l : @list.List[A]) -> @list.List[A] {
  if sos_mem(x, l) {
    l
  } else {
    @list.List::cons(x, l)
  }
}

///|
/// [Sos_lib.union]
pub fn[A : SosKey] union(
  l1 : @list.List[A],
  l2 : @list.List[A],
) -> @list.List[A] {
  lfold_right(sos_insert, l1, l2)
}

///|
/// [Sos_lib.subtract]
pub fn[A : SosKey] subtract(
  l1 : @list.List[A],
  l2 : @list.List[A],
) -> @list.List[A] {
  lfilter(x => !sos_mem(x, l2), l1)
}

// ---------------------------------------------------------------------------
// Common measure predicates to use with "sort".
// ---------------------------------------------------------------------------

///|
/// [Sos_lib.increasing]
pub fn[A, B : SosKey] increasing(
  f : (A) -> B raise?,
  x : A,
  y : A,
) -> Bool raise? {
  // [f x <? f y]: OCaml evaluates [f y] first
  let fy = f(y)
  let fx = f(x)
  sos_lt(fx, fy)
}

// ---------------------------------------------------------------------------
// Sorting.
// ---------------------------------------------------------------------------

///|
/// [Sos_lib.sort]: the quicksort of HOL Light ([cmp piv x] puts [x] after
/// the pivot)
pub fn[A] sort(
  cmp : (A, A) -> Bool raise?,
  lis : @list.List[A],
) -> @list.List[A] raise? {
  match lis {
    Empty => @list.List([])
    More(piv, tail=rest) => {
      let (r, l) = lpartition(x => cmp(piv, x), rest)
      let sr = sort(cmp, r)
      let sl = sort(cmp, l)
      lappend(sl, @list.List::cons(piv, sr))
    }
  }
}

// ---------------------------------------------------------------------------
// Removing adjacent (NB!) equal elements from list.
// ---------------------------------------------------------------------------

///|
/// [uniq] ([eq] is [( =? )])
fn[A] sos_uniq(eq : (A, A) -> Bool, l : @list.List[A]) -> @list.List[A] {
  match l {
    More(x, tail=More(y, ..) as t) => {
      let t2 = sos_uniq(eq, t)
      if eq(x, y) {
        t2
      } else {
        @list.List::cons(x, t2)
      }
    }
    _ => l
  }
}

// ---------------------------------------------------------------------------
// Convert list into set by eliminating duplicates.
// ---------------------------------------------------------------------------

///|
/// [Sos_lib.setify]
pub fn[A : SosKey] setify(s : @list.List[A]) -> @list.List[A] {
  sos_uniq(sos_eq, sort(sos_le, s))
}

// ---------------------------------------------------------------------------
// Polymorphic finite partial functions via Patricia trees.
//
// The point of this strange representation is that it is canonical (equal
// functions have the same encoding) yet reasonably efficient on average.
//
// Idea due to Diego Olivier Fernandez Pons (OCaml list, 2003/11/10).
// ---------------------------------------------------------------------------

///|
/// [Sos_lib.func]
pub(all) enum Func[A, B] {
  Empty
  Leaf(Int32, @list.List[(A, B)])
  Branch(Int32, Int32, Func[A, B], Func[A, B])
}

///|
pub impl[A : SosHash, B : SosHash] SosHash for Func[A, B] with fn sos_repr(self) {
  match self {
    Empty => Imm(0L)
    Leaf(h, l) => Block(0, [h, l])
    Branch(p, b, l, r) => Block(1, [p, b, l, r])
  }
}

///|
pub impl[A : SosKey, B : SosKey] SosKey for Func[A, B] with fn sos_compare(x, y) {
  match (x, y) {
    (Empty, Empty) => 0
    (Empty, _) => -1
    (_, Empty) => 1
    (Leaf(h1, l1), Leaf(h2, l2)) => {
      let c = h1.compare(h2)
      if c != 0 {
        c
      } else {
        SosKey::sos_compare(l1, l2)
      }
    }
    (Leaf(_), Branch(_)) => -1
    (Branch(_), Leaf(_)) => 1
    (Branch(p1, b1, l1, r1), Branch(p2, b2, l2, r2)) => {
      let c = p1.compare(p2)
      if c != 0 {
        return c
      }
      let c = b1.compare(b2)
      if c != 0 {
        return c
      }
      let c = SosKey::sos_compare(l1, l2)
      if c != 0 {
        return c
      }
      SosKey::sos_compare(r1, r2)
    }
  }
}

// ---------------------------------------------------------------------------
// Undefined function.
// ---------------------------------------------------------------------------

///|
/// [Sos_lib.undefined]
pub fn[A, B] undefined() -> Func[A, B] {
  Empty
}

// ---------------------------------------------------------------------------
// In case of equality comparison worries, better use this.
// ---------------------------------------------------------------------------

///|
/// [Sos_lib.is_undefined]
pub fn[A, B] is_undefined(f : Func[A, B]) -> Bool {
  f is Empty
}

// ---------------------------------------------------------------------------
// Operation analogous to "map" for lists.
// ---------------------------------------------------------------------------

///|
/// [map_list] (OCaml evaluates the tail first)
fn[A, B, C] mapf_list(
  f : (B) -> C raise?,
  l : @list.List[(A, B)],
) -> @list.List[(A, C)] raise? {
  match l {
    Empty => @list.List([])
    More((x, y), tail=t) => {
      let t2 = mapf_list(f, t)
      @list.List::cons((x, f(y)), t2)
    }
  }
}

///|
/// [Sos_lib.mapf] (OCaml evaluates the right subtree first)
pub fn[A, B, C] mapf(f : (B) -> C raise?, t : Func[A, B]) -> Func[A, C] raise? {
  match t {
    Empty => Empty
    Leaf(h, l) => Leaf(h, mapf_list(f, l))
    Branch(p, b, l, r) => {
      let r2 = mapf(f, r)
      let l2 = mapf(f, l)
      Branch(p, b, l2, r2)
    }
  }
}

// ---------------------------------------------------------------------------
// Operations analogous to "fold" for lists.
// ---------------------------------------------------------------------------

///|
/// [Sos_lib.foldl]
pub fn[A, B, C] foldl(
  f : (A, B, C) -> A raise?,
  a : A,
  t : Func[B, C],
) -> A raise? {
  match t {
    Empty => a
    Leaf(_, l) => {
      let mut acc = a
      let mut l = l
      while l is More((x, y), tail~) {
        acc = f(acc, x, y)
        l = tail
      }
      acc
    }
    Branch(_, _, l, r) => foldl(f, foldl(f, a, l), r)
  }
}

///|
/// [Sos_lib.foldr]
pub fn[A, B, C] foldr(
  f : (A, B, C) -> C raise?,
  t : Func[A, B],
  a : C,
) -> C raise? {
  match t {
    Empty => a
    Leaf(_, l) =>
      lfold_right((xy : (A, B), acc : C) => f(xy.0, xy.1, acc), l, a)
    Branch(_, _, l, r) => foldr(f, l, foldr(f, r, a))
  }
}

// ---------------------------------------------------------------------------
// Redefinition and combination.
// ---------------------------------------------------------------------------

///|
/// [ldb]: the lowest bit where [x] and [y] differ
fn sos_ldb(x : Int32, y : Int32) -> Int32 {
  let z = x ^ y
  z & -z
}

///|
/// [newbranch]
fn[A, B] sos_newbranch(
  p1 : Int32,
  t1 : Func[A, B],
  p2 : Int32,
  t2 : Func[A, B],
) -> Func[A, B] {
  let b = sos_ldb(p1, p2)
  let p = p1 & (b - 1)
  if (p1 & b) == 0 {
    Branch(p, b, t1, t2)
  } else {
    Branch(p, b, t2, t1)
  }
}

///|
/// [define_list]
fn[A : SosKey, B] sos_define_list(
  xy : (A, B),
  l : @list.List[(A, B)],
) -> @list.List[(A, B)] {
  match l {
    More(ab, tail=t) => {
      let (x, _) = xy
      let (a, _) = ab
      if sos_eq(x, a) {
        @list.List::cons(xy, t)
      } else if sos_lt(x, a) {
        @list.List::cons(xy, l)
      } else {
        @list.List::cons(ab, sos_define_list(xy, t))
      }
    }
    Empty => @list.List::singleton(xy)
  }
}

///|
/// [combine_list]
fn[A : SosKey, B] sos_combine_list(
  op : (B, B) -> B raise?,
  z : (B) -> Bool raise?,
  l1 : @list.List[(A, B)],
  l2 : @list.List[(A, B)],
) -> @list.List[(A, B)] raise? {
  match (l1, l2) {
    (Empty, _) => l2
    (_, Empty) => l1
    (More(xy1, tail=t1), More(xy2, tail=t2)) => {
      let (x1, y1) = xy1
      let (x2, y2) = xy2
      if sos_lt(x1, x2) {
        @list.List::cons(xy1, sos_combine_list(op, z, t1, l2))
      } else if sos_lt(x2, x1) {
        @list.List::cons(xy2, sos_combine_list(op, z, l1, t2))
      } else {
        let y = op(y1, y2)
        let l = sos_combine_list(op, z, t1, t2)
        if z(y) {
          l
        } else {
          @list.List::cons((x1, y), l)
        }
      }
    }
  }
}

///|
/// [Sos_lib.( |-> )]: [fpf_update(x, y, t)] is [(x |-> y) t]
pub fn[A : SosKey, B] fpf_update(x : A, y : B, t : Func[A, B]) -> Func[A, B] {
  let k = sos_hash(x)
  fn upd(t : Func[A, B]) -> Func[A, B] {
    match t {
      Empty => Leaf(k, @list.List::singleton((x, y)))
      Leaf(h, l) =>
        if h == k {
          Leaf(h, sos_define_list((x, y), l))
        } else {
          sos_newbranch(h, t, k, Leaf(k, @list.List::singleton((x, y))))
        }
      Branch(p, b, l, r) =>
        if (k & (b - 1)) != p {
          sos_newbranch(p, t, k, Leaf(k, @list.List::singleton((x, y))))
        } else if (k & b) == 0 {
          Branch(p, b, upd(l), r)
        } else {
          Branch(p, b, l, upd(r))
        }
    }
  }

  upd(t)
}

///|
/// [Sos_lib.combine]: the pointwise combination of two functions with
/// [op], dropping the results satisfying [z]
pub fn[A : SosKey, B] combine(
  op : (B, B) -> B raise?,
  z : (B) -> Bool raise?,
  t1 : Func[A, B],
  t2 : Func[A, B],
) -> Func[A, B] raise? {
  match (t1, t2) {
    (Empty, _) => t2
    (_, Empty) => t1
    (Leaf(h1, l1), Leaf(h2, l2)) =>
      if h1 == h2 {
        let l = sos_combine_list(op, z, l1, l2)
        if l is Empty {
          Empty
        } else {
          Leaf(h1, l)
        }
      } else {
        sos_newbranch(h1, t1, h2, t2)
      }
    (Leaf(k, _) as lf, Branch(p, b, l, r) as br)
    | (Branch(p, b, l, r) as br, Leaf(k, _) as lf) =>
      if (k & (b - 1)) == p {
        if (k & b) == 0 {
          let l2 = combine(op, z, lf, l)
          if is_undefined(l2) {
            r
          } else {
            Branch(p, b, l2, r)
          }
        } else {
          let r2 = combine(op, z, lf, r)
          if is_undefined(r2) {
            l
          } else {
            Branch(p, b, l, r2)
          }
        }
      } else {
        sos_newbranch(k, lf, p, br)
      }
    (Branch(p1, b1, l1, r1), Branch(p2, b2, l2, r2)) =>
      if b1 < b2 {
        if (p2 & (b1 - 1)) != p1 {
          sos_newbranch(p1, t1, p2, t2)
        } else if (p2 & b1) == 0 {
          let l = combine(op, z, l1, t2)
          if is_undefined(l) {
            r1
          } else {
            Branch(p1, b1, l, r1)
          }
        } else {
          let r = combine(op, z, r1, t2)
          if is_undefined(r) {
            l1
          } else {
            Branch(p1, b1, l1, r)
          }
        }
      } else if b2 < b1 {
        if (p1 & (b2 - 1)) != p2 {
          sos_newbranch(p1, t1, p2, t2)
        } else if (p1 & b2) == 0 {
          let l = combine(op, z, t1, l2)
          if is_undefined(l) {
            r2
          } else {
            Branch(p2, b2, l, r2)
          }
        } else {
          let r = combine(op, z, t1, r2)
          if is_undefined(r) {
            l2
          } else {
            Branch(p2, b2, l2, r)
          }
        }
      } else if p1 == p2 {
        let l = combine(op, z, l1, l2)
        let r = combine(op, z, r1, r2)
        if is_undefined(l) {
          r
        } else if is_undefined(r) {
          l
        } else {
          Branch(p1, b1, l, r)
        }
      } else {
        sos_newbranch(p1, t1, p2, t2)
      }
  }
}

// ---------------------------------------------------------------------------
// Special case of point function.
// ---------------------------------------------------------------------------

///|
/// [Sos_lib.( |=> )]: the function defined only at [x]
pub fn[A : SosKey, B] fpf_single(x : A, y : B) -> Func[A, B] {
  fpf_update(x, y, undefined())
}

// ---------------------------------------------------------------------------
// Grab an arbitrary element.
// ---------------------------------------------------------------------------

///|
/// [Sos_lib.choose]
pub fn[A, B] choose(t : Func[A, B]) -> (A, B) raise {
  match t {
    Empty => raise Failure("choose: completely undefined function")
    Leaf(_, l) => lhd(l)
    Branch(_, _, t1, _) => choose(t1)
  }
}

// ---------------------------------------------------------------------------
// Application.
// ---------------------------------------------------------------------------

///|
/// [applyd]
fn[A : SosKey, B] applyd(
  f : Func[A, B],
  d : (A) -> B raise?,
  x : A,
) -> B raise? {
  let k = sos_hash(x)
  let mut t = f
  while true {
    match t {
      Leaf(h, l) if h == k => {
        // apply_listd
        let mut l = l
        while l is More((a, b), tail~) {
          if sos_eq(x, a) {
            return b
          } else if sos_gt(x, a) {
            l = tail
          } else {
            return d(x)
          }
        }
        return d(x)
      }
      Branch(_, b, l, r) => t = if (k & b) == 0 { l } else { r }
      _ => return d(x)
    }
  }
  abort("unreachable")
}

///|
/// [Sos_lib.apply] ([Failure "apply"] where [f] is undefined)
pub fn[A : SosKey, B] apply(f : Func[A, B], x : A) -> B raise {
  applyd(f, _ => raise Failure("apply"), x)
}

///|
/// [Sos_lib.tryapplyd]: [f(a)], or [d] where [f] is undefined
pub fn[A : SosKey, B] tryapplyd(f : Func[A, B], a : A, d : B) -> B {
  applyd(f, _ => d, a)
}

// ---------------------------------------------------------------------------
// Undefinition.
// ---------------------------------------------------------------------------

///|
/// [undefine_list] ([None]: [x] is not bound, the list is unchanged)
fn[A : SosKey, B] sos_undefine_list(
  x : A,
  l : @list.List[(A, B)],
) -> @list.List[(A, B)]? {
  match l {
    More(ab, tail=t) => {
      let (a, _) = ab
      if sos_eq(x, a) {
        Some(t)
      } else if sos_lt(x, a) {
        None
      } else {
        match sos_undefine_list(x, t) {
          None => None
          Some(t2) => Some(@list.List::cons(ab, t2))
        }
      }
    }
    Empty => None
  }
}

///|
/// [und] ([None]: unchanged, i.e. upstream's physical equality)
fn[A : SosKey, B] sos_undefine_tree(
  x : A,
  k : Int32,
  t : Func[A, B],
) -> Func[A, B]? {
  match t {
    Leaf(h, l) if h == k =>
      match sos_undefine_list(x, l) {
        None => None
        Some(Empty) => Some(Empty)
        Some(l2) => Some(Leaf(h, l2))
      }
    Branch(p, b, l, r) if (k & (b - 1)) == p =>
      if (k & b) == 0 {
        match sos_undefine_tree(x, k, l) {
          None => None
          Some(l2) =>
            if is_undefined(l2) {
              Some(r)
            } else {
              Some(Branch(p, b, l2, r))
            }
        }
      } else {
        match sos_undefine_tree(x, k, r) {
          None => None
          Some(r2) =>
            if is_undefined(r2) {
              Some(l)
            } else {
              Some(Branch(p, b, l, r2))
            }
        }
      }
    _ => None
  }
}

///|
/// [Sos_lib.undefine]: [t] without its binding of [x]
pub fn[A : SosKey, B] undefine(x : A, t : Func[A, B]) -> Func[A, B] {
  let k = sos_hash(x)
  match sos_undefine_tree(x, k, t) {
    None => t
    Some(t2) => t2
  }
}

// ---------------------------------------------------------------------------
// Mapping to sorted-list representation of the graph, domain and range.
// ---------------------------------------------------------------------------

///|
/// [Sos_lib.graph]: the bindings sorted by keys (see the header)
pub fn[A : SosKey, B] graph(f : Func[A, B]) -> @list.List[(A, B)] {
  let l = foldl((a, x, y) => @list.List::cons((x, y), a), @list.List([]), f)
  sos_uniq(
    (xy1, xy2) => sos_eq(xy1.0, xy2.0),
    sort((xy1, xy2) => sos_le(xy1.0, xy2.0), l),
  )
}

///|
/// [Sos_lib.dom]: the sorted keys
pub fn[A : SosKey, B] dom(f : Func[A, B]) -> @list.List[A] {
  setify(foldl((a, x, _) => @list.List::cons(x, a), @list.List([]), f))
}

// ---------------------------------------------------------------------------
// More parser basics.
// ---------------------------------------------------------------------------

///|
/// [Noparse]
priv suberror Noparse

///|
/// The character classes of [isspace] and [isnum] ([ctable]).
let sos_ctable : Array[Int32] = {
  let spaces = " \t\n\r"
  let separators = ",;"
  let brackets = "()[]{}"
  let symbs = "\\!@#$%^&*-+|\\<=>/?~.:"
  let alphas = "'abcdefghijklmnopqrstuvwxyz_ABCDEFGHIJKLMNOPQRSTUVWXYZ"
  let nums = "0123456789"
  let ctable = Array::make(256, 0)
  for c in spaces {
    ctable[c.to_int()] = 1
  }
  for c in separators {
    ctable[c.to_int()] = 2
  }
  for c in brackets {
    ctable[c.to_int()] = 4
  }
  for c in symbs {
    ctable[c.to_int()] = 8
  }
  for c in alphas {
    ctable[c.to_int()] = 16
  }
  for c in nums {
    ctable[c.to_int()] = 32
  }
  ctable
}

///|
/// [charcode]: the code of the first byte of [s]
fn sos_charcode(s : String) -> Int32 raise @clib.InvalidArgument {
  match s.iter().next() {
    None => raise @clib.InvalidArgument("index out of bounds")
    Some(c) => {
      let k = c.to_int()
      // the first UTF-8 byte of a non-ASCII character is not classified
      if k < 0x80 {
        k
      } else {
        0x80
      }
    }
  }
}

///|
/// [Sos_lib.isspace]: whether the first character of [c] is a space
pub fn isspace(c : String) -> Bool raise @clib.InvalidArgument {
  sos_ctable[sos_charcode(c)] == 1
}

///|
/// [Sos_lib.isnum]: whether the first character of [c] is a digit
pub fn isnum(c : String) -> Bool raise @clib.InvalidArgument {
  sos_ctable[sos_charcode(c)] == 32
}

///|
/// [Sos_lib.parser_or]
pub fn[I, A] parser_or(
  p1 : (I) -> A raise,
  p2 : (I) -> A raise,
) -> (I) -> A raise {
  fn(input) raise {
    p1(input) catch {
      Noparse => p2(input)
      e => raise e
    }
  }
}

///|
/// [Sos_lib.( ++ )]
pub fn[I, A, R, B, S] parser_seq(
  p1 : (I) -> (A, R) raise,
  p2 : (R) -> (B, S) raise,
) -> (I) -> ((A, B), S) raise {
  fn(input) raise {
    let (result1, rest1) = p1(input)
    let (result2, rest2) = p2(rest1)
    ((result1, result2), rest2)
  }
}

///|
/// [Sos_lib.many]
pub fn[I, A] many(prs : (I) -> (A, I) raise) -> (I) -> (@list.List[A], I) raise {
  fn(input) raise {
    let results = []
    let mut input = input
    while true {
      let (result, next) = prs(input) catch {
        Noparse => break
        e => raise e
      }
      results.push(result)
      input = next
    }
    (@list.List(results), input)
  }
}

///|
/// [Sos_lib.( >> )]
pub fn[I, A, R, B] parser_map(
  prs : (I) -> (A, R) raise,
  treatment : (A) -> B raise,
) -> (I) -> (B, R) raise {
  fn(input) raise {
    let (result, rest) = prs(input)
    (treatment(result), rest)
  }
}

///|
/// [fix]
fn[I, A] sos_fix(err : String, prs : (I) -> A raise) -> (I) -> A raise {
  fn(input) raise {
    prs(input) catch {
      Noparse => raise Failure(err + " expected")
      e => raise e
    }
  }
}

///|
/// [Sos_lib.listof]
pub fn[I, A, R, B] listof(
  prs : (I) -> (A, R) raise,
  sep : (R) -> (B, I) raise,
  err : String,
) -> (I) -> (@list.List[A], R) raise {
  parser_map(
    parser_seq(
      prs,
      many(parser_map(parser_seq(sep, sos_fix(err, prs)), x => x.1)),
    ),
    ht => @list.List::cons(ht.0, ht.1),
  )
}

///|
/// [Sos_lib.possibly]
pub fn[I, A] possibly(
  prs : (I) -> (A, I) raise,
) -> (I) -> (@list.List[A], I) raise {
  fn(input) raise {
    try prs(input) catch {
      Noparse => (@list.List([]), input)
      e => raise e
    } noraise {
      (x, rest) => (@list.List::singleton(x), rest)
    }
  }
}

///|
/// [Sos_lib.some]
pub fn[A] some(
  p : (A) -> Bool raise,
) -> (@list.List[A]) -> (A, @list.List[A]) raise {
  fn(input) raise {
    match input {
      Empty => raise Noparse
      More(h, tail=t) => if p(h) { (h, t) } else { raise Noparse }
    }
  }
}

///|
/// [Sos_lib.a]: the token [tok]
pub fn[A : Eq] a(tok : A) -> (@list.List[A]) -> (A, @list.List[A]) raise {
  some(item => item == tok)
}

///|
/// [Sos_lib.atleast]: at least [n] times [prs]
pub fn[I, A] atleast(
  n : Int32,
  prs : (I) -> (A, I) raise,
) -> (I) -> (@list.List[A], I) raise {
  fn(i) raise {
    let p = if n <= 0 {
      many(prs)
    } else {
      parser_map(parser_seq(prs, atleast(n - 1, prs)), ht => {
        @list.List::cons(ht.0, ht.1)
      })
    }
    p(i)
  }
}

// ---------------------------------------------------------------------------
// Files (see the header).
// ---------------------------------------------------------------------------

///|
/// OCaml's [Sys_error msg]
#derive(Debug)
pub(all) suberror SosSysError {
  SosSysError(String)
}

///|
/// Not in upstream: the file operations of the SOS code.
/// - [get_temp_dir_name]: [Filename.get_temp_dir_name ()];
/// - [temp_file(prefix, suffix)]: [Filename.temp_file prefix suffix]
///   (creates an empty file with a fresh name in the temporary directory
///   and returns its name);
/// - [read_file(name)]: the contents of the file ([open_in] then reading
///   everything);
/// - [write_file(name, s)]: [open_out] (creating or truncating the file)
///   then [output_string] and [close_out];
/// - [remove(name)]: [Sys.remove].
pub(all) struct SosFileSystem {
  get_temp_dir_name : () -> String
  temp_file : (String, String) -> String raise SosSysError
  read_file : (String) -> String raise SosSysError
  write_file : (String, String) -> Unit raise SosSysError
  remove : (String) -> Unit raise SosSysError
}

///|
/// [Filename.concat]
fn sos_filename_concat(dir : String, file : String) -> String {
  if dir.length() == 0 || dir.has_suffix("/") {
    dir + file
  } else {
    dir + "/" + file
  }
}

///|
/// The name of the [n]-th temporary file ([Filename.temp_file]'s format
/// [prefix ^ "%06x" ^ suffix], the counter replacing OCaml's random number).
fn sos_temp_file_name(
  dir : String,
  prefix : String,
  n : Int32,
  suffix : String,
) -> String {
  let mut hex = (n & 0xFFFFFF).to_string(radix=16)
  while hex.length() < 6 {
    hex = "0" + hex
  }
  sos_filename_concat(dir, prefix + hex + suffix)
}

///|
/// The default file system: no file can be opened.
fn sos_no_file_system() -> SosFileSystem {
  let no_such_file = (name : String) => {
    SosSysError(name + ": No such file or directory")
  }
  {
    get_temp_dir_name: () => "/tmp",
    temp_file: (prefix, suffix) => {
      raise no_such_file(sos_temp_file_name("/tmp", prefix, 0, suffix))
    },
    read_file: name => raise no_such_file(name),
    write_file: (name, _) => raise no_such_file(name),
    remove: name => raise no_such_file(name),
  }
}

///|
/// Not in upstream: an in-memory file system (temporary directory
/// ["/tmp"]), e.g. to run the SOS code with a CSDP simulated by the
/// [Sys.command] hook of sos.mbt.
pub fn sos_memory_file_system() -> SosFileSystem {
  let files : Map[String, String] = Map([])
  let counter = Ref(0)
  let no_such_file = (name : String) => {
    SosSysError(name + ": No such file or directory")
  }
  {
    get_temp_dir_name: () => "/tmp",
    temp_file: (prefix, suffix) => {
      while true {
        counter.val += 1
        let name = sos_temp_file_name("/tmp", prefix, counter.val, suffix)
        if !files.contains(name) {
          files[name] = ""
          return name
        }
      }
      abort("unreachable")
    },
    read_file: name => {
      match files.get(name) {
        Some(s) => s
        None => raise no_such_file(name)
      }
    },
    write_file: (name, s) => files[name] = s,
    remove: name => {
      if files.contains(name) {
        files.remove(name)
      } else {
        raise no_such_file(name)
      }
    },
  }
}

///|
let sos_file_system : Ref[SosFileSystem] = Ref(sos_no_file_system())

///|
/// Not in upstream: sets the file system used by the SOS code.
pub fn set_sos_file_system(fs : SosFileSystem) -> Unit {
  sos_file_system.val = fs
}

///|
/// Not in upstream: the file system used by the SOS code.
pub fn get_sos_file_system() -> SosFileSystem {
  sos_file_system.val
}

///|
/// [Sos_lib.temp_path] ([Filename.get_temp_dir_name ()]; a function, see
/// the header)
pub fn temp_path() -> String {
  (sos_file_system.val.get_temp_dir_name)()
}

///|
/// [Filename.temp_file prefix suffix]
fn sos_temp_file(prefix : String, suffix : String) -> String raise SosSysError {
  (sos_file_system.val.temp_file)(prefix, suffix)
}

///|
/// [Sys.remove]
fn sos_sys_remove(name : String) -> Unit raise SosSysError {
  (sos_file_system.val.remove)(name)
}

// ---------------------------------------------------------------------------
// Convenient conversion between files and (lists of) strings.
// ---------------------------------------------------------------------------

///|
/// [strings_of_file]: the lines of the file (as read by [input_line])
fn strings_of_file(filename : String) -> @list.List[String] raise Failure {
  let data = (sos_file_system.val.read_file)(filename) catch {
    SosSysError(_) => raise Failure("strings_of_file: can't open " + filename)
  }
  let lines = []
  let buf = StringBuilder()
  let mut pending = false
  for c in data {
    if c == '\n' {
      lines.push(buf.to_string())
      buf.reset()
      pending = false
    } else {
      buf.write_char(c)
      pending = true
    }
  }
  if pending {
    lines.push(buf.to_string())
  }
  @list.List(lines)
}

///|
/// [Sos_lib.string_of_file]: the lines of the file joined with newlines
pub fn string_of_file(filename : String) -> String raise Failure {
  sos_string_concat("\n", strings_of_file(filename))
}

///|
/// [Sos_lib.file_of_string]: writes [s] to the file [filename]
pub fn file_of_string(filename : String, s : String) -> Unit raise SosSysError {
  (sos_file_system.val.write_file)(filename, s)
}

// ---------------------------------------------------------------------------
// Iterative deepening.
// ---------------------------------------------------------------------------

///|
/// [deepen]
fn[A] deepen(f : (Int32) -> A raise, n : Int32) -> A raise {
  let mut n = n
  while true {
    try f(n) catch {
      Failure(_) => n = n + 1
      e => raise e
    } noraise {
      r => return r
    }
  }
  abort("unreachable")
}

///|
/// [Sos_lib.TooDeep]
#derive(Debug)
pub(all) suberror TooDeep

///|
/// [Sos_lib.deepen_until]: [f(n)], [f(n + 1)], ... up to [f(limit)] (no
/// limit if [limit] is negative) until one does not raise [Failure]
pub fn[A] deepen_until(
  limit : Int32,
  f : (Int32) -> A raise,
  n : Int32,
) -> A raise {
  let c = limit.compare(0)
  if c == 0 {
    raise TooDeep
  } else if c < 0 {
    deepen(f, n)
  } else {
    let mut n = n
    while true {
      try f(n) catch {
        Failure(_) => if n == limit { raise TooDeep } else { n = n + 1 }
        e => raise e
      } noraise {
        r => return r
      }
    }
    abort("unreachable")
  }
}
