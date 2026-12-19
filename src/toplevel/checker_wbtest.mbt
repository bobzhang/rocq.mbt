// Tests of `rocq check` (src/checker) on libraries compiled in this
// process (as in ccompile_wbtest.mbt): sound libraries are accepted, with
// the context summary of -o; libraries whose segments were tampered with
// are rejected with upstream's errors (with a valid digest re-computed, the
// kernel sees the change; without it, the file is corrupted).

///|
/// The segments of the .vo file [f] (name, data), in order.
fn ck_segments(f : String) -> Array[(String, Bytes)] raise {
  let ch = @lib.ObjFile::open_in(file=f, @fs.read_file_to_bytes(f))
  ch.segments().map(s => (s.0, ch.get_segment(s.0).0))
}

///|
/// [data] with every occurrence of [old] replaced by [new] (of the same
/// length), and the number of replacements.
fn ck_replace(data : Bytes, old : Bytes, new : Bytes) -> (Bytes, Int32) {
  let a = data.to_array()
  let n = old.length()
  let mut count = 0
  let mut i = 0
  while i + n <= a.length() {
    let mut ok = true
    for j in 0..<n {
      if a[i + j] != old[j] {
        ok = false
        break
      }
    }
    if ok {
      for j in 0..<n {
        a[i + j] = new[j]
      }
      count += 1
      i += n
    } else {
      i += 1
    }
  }
  (Bytes::from_array(a), count)
}

///|
/// Replace, in the segment [seg] of the .vo file [f], the string [old] of
/// the string table by [new] (same length, ASCII), and write the file
/// back, with a valid digest when [redigest] (else the old digest is kept,
/// as a change on disk would). Returns the number of replacements.
fn ck_tamper(
  f : String,
  seg : String,
  old : String,
  new : String,
  redigest~ : Bool = true,
) -> Int32 raise {
  let enc = (s : String) => {
    // a VoCodec string: its length then its characters (ASCII: 1 byte each)
    let a : Array[Byte] = [s.length().to_byte()]
    for c in s {
      a.push(c.to_int().to_byte())
    }
    Bytes::from_array(a)
  }
  let segs = ck_segments(f)
  let mut count = 0
  let segs = segs.map(s => {
    if s.0 == seg {
      let (d, n) = ck_replace(s.1, enc(old), enc(new))
      count = n
      (s.0, d)
    } else {
      s
    }
  })
  let data = vf_rebuild(segs)
  if redigest {
    @fs.write_bytes_to_file(f, data)
  } else {
    // keep the original digests: splice the new segment bytes in place
    let orig = @fs.read_file_to_bytes(f)
    let (d, _) = ck_replace(orig, enc(old), enc(new))
    @fs.write_bytes_to_file(f, d)
  }
  count
}

///|
fn ck_check(dir : String, args : Array[String]) -> String {
  tc_hide(@checker.rocqchk_capture(args), dir)
}

///|
let ck_nat_bin : String =
  #|Inductive nat : Set := O : nat | S : forall _ : nat, nat.
  #|Inductive bin : Set := T : bin | F : bin.
  #|Definition one : nat := S O.
  #|Definition ttt : bin := T.
  #|Definition tyy : Set := nat.
  #|Definition tzz : Type := Set.
  #|

///|
test "check: sound libraries, with the context summary" {
  let dir = tc_tmpdir("check_ok")
  defer tc_rm_rf(dir)
  tc_write(dir + "/B.v", ck_nat_bin)
  tc_write(
    dir + "/A.v",
    (
      #|Require Import Lib.B.
      #|Fixpoint plus (n m : nat) : nat := match n with O => m | S p => S (plus p m) end.
      #|Inductive eq (A : Type) (x : A) : forall _ : A, Prop := eq_refl : eq A x x.
      #|Lemma plus_O : forall n, eq nat (plus O n) n. Proof (fun n => eq_refl nat n).
      #|Module M. Definition p := one. Definition two := S p. End M.
      #|Module Type MT. Parameter p : nat. End MT.
      #|Module F (X : MT). Definition q := S X.p. End F.
      #|Module N := F M.
      #|Polymorphic Definition pid@{u} (A : Type@{u}) (a : A) := a.
      #|Axiom ax : bin.
      #|Record r := { f1 : nat; f2 : bin }.
      #|CoInductive s : Type := C : forall (_ : nat) (_ : s), s.
      #|Definition x : nat := one.
      #|
    ),
  )
  inspect(
    tc_compile([
      "-noinit",
      "-w",
      "-deprecated-exact-proof",
      "-R",
      dir,
      "Lib",
      dir + "/B.v",
    ]),
    content="",
  )
  inspect(
    tc_compile([
      "-noinit",
      "-w",
      "-deprecated-exact-proof",
      "-R",
      dir,
      "Lib",
      dir + "/A.v",
    ]),
    content="",
  )
  inspect(
    ck_check(dir, ["-boot", "-Q", dir, "Lib", "Lib.A"]),
    content=(
      #|[intern <dir>/A.vo ...
      #| done]
      #|
      #|[intern <dir>/B.vo ...
      #| done]
      #|
      #|
      #|Ordered list:
      #|  Lib.B
      #|  Lib.A
      #|  
      #|Checking library: Lib.B
      #|  checking module: Lib.B
      #|  checking cst:Lib.B.nat_rect
      #|  checking cst:Lib.B.nat_ind
      #|  checking cst:Lib.B.nat_rec
      #|  checking cst:Lib.B.nat_sind
      #|  checking cst:Lib.B.bin_rect
      #|  checking cst:Lib.B.bin_ind
      #|  checking cst:Lib.B.bin_rec
      #|  checking cst:Lib.B.bin_sind
      #|  checking cst:Lib.B.one
      #|  checking cst:Lib.B.ttt
      #|  checking cst:Lib.B.tyy
      #|  checking cst:Lib.B.tzz
      #|Checking library: Lib.A
      #|  checking module: Lib.A
      #|  checking cst:Lib.A.plus
      #|  checking cst:Lib.A.eq_rect
      #|  checking cst:Lib.A.eq_ind
      #|  checking cst:Lib.A.eq_rec
      #|  checking cst:Lib.A.eq_sind
      #|  checking cst:Lib.A.plus_O
      #|  checking module: Lib.A.M
      #|  checking cst:Lib.A.M.p
      #|  checking cst:Lib.A.M.two
      #|  checking module type: Lib.A.MT
      #|  checking cst:Lib.A.MT.p
      #|  checking module: Lib.A.F
      #|  checking module type: Lib.A.X
      #|  checking cst:Lib.A.X.p
      #|  checking cst:Lib.A.F.q
      #|  checking module: Lib.A.N
      #|  checking cst:Lib.A.N.q
      #|  checking cst:Lib.A.pid
      #|  checking cst:Lib.A.ax
      #|  checking cst:Lib.A.f1
      #|  checking cst:Lib.A.f2
      #|  checking cst:Lib.A.x
      #|Modules were successfully checked
      #|
    ),
  )
  inspect(
    ck_check(dir, ["-boot", "-silent", "-Q", dir, "Lib", "-o", "Lib.A"]),
    content=(
      #|
      #|CONTEXT SUMMARY
      #|===============
      #|
      #|* Theory: Set is predicative
      #|
      #|* Theory: Rewrite rules are not allowed
      #|
      #|* Axioms:
      #|    Lib.A.ax
      #|
      #|* Constants/Inductives relying on type-in-type: <none>
      #|
      #|* Constants/Inductives relying on unsafe (co)fixpoints: <none>
      #|
      #|* Inductives whose positivity is assumed: <none>
      #|
      #|* Inductives relying on indices not mattering:
      #|    Lib.A.eq
      #|
    ),
  )
  inspect(
    ck_check(dir, [
      "-boot",
      "-silent",
      "-Q",
      dir,
      "Lib",
      "-axiom-free",
      dir + "/A.vo",
    ]),
    content=(
      #|Fatal Error: User error: Axioms or unsafe features found (-axiom-free).
      #|[exit 1]
      #|
    ),
  )
  // -norec: the dependencies are admitted
  inspect(
    ck_check(dir, ["-boot", "-Q", dir, "Lib", "-norec", "Lib.A"]),
    content=(
      #|[intern <dir>/A.vo ...
      #| done]
      #|
      #|[intern <dir>/B.vo ...
      #| done]
      #|
      #|
      #|Ordered list:
      #|  Lib.B
      #|  Lib.A
      #|  
      #|Admitting library: Lib.B
      #|Checking library: Lib.A
      #|  checking module: Lib.A
      #|  checking cst:Lib.A.plus
      #|  checking cst:Lib.A.eq_rect
      #|  checking cst:Lib.A.eq_ind
      #|  checking cst:Lib.A.eq_rec
      #|  checking cst:Lib.A.eq_sind
      #|  checking cst:Lib.A.plus_O
      #|  checking module: Lib.A.M
      #|  checking cst:Lib.A.M.p
      #|  checking cst:Lib.A.M.two
      #|  checking module type: Lib.A.MT
      #|  checking cst:Lib.A.MT.p
      #|  checking module: Lib.A.F
      #|  checking module type: Lib.A.X
      #|  checking cst:Lib.A.X.p
      #|  checking cst:Lib.A.F.q
      #|  checking module: Lib.A.N
      #|  checking cst:Lib.A.N.q
      #|  checking cst:Lib.A.pid
      #|  checking cst:Lib.A.ax
      #|  checking cst:Lib.A.f1
      #|  checking cst:Lib.A.f2
      #|  checking cst:Lib.A.x
      #|Modules were successfully checked
      #|
    ),
  )
}

///|
test "check: tampered libraries are rejected" {
  let dir = tc_tmpdir("check_tamper")
  defer tc_rm_rf(dir)
  tc_write(dir + "/B.v", ck_nat_bin)
  tc_write(
    dir + "/A.v",
    (
      #|Require Import Lib.B.
      #|Definition x : nat := one.
      #|
    ),
  )
  tc_write(
    dir + "/I.v",
    (
      #|Require Import Lib.B.
      #|Inductive w : Set := W : forall _ : tyy, w.
      #|
    ),
  )
  for f in ["B", "A", "I"] {
    inspect(
      tc_compile([
        "-noinit",
        "-w",
        "-deprecated-exact-proof",
        "-R",
        dir,
        "Lib",
        dir + "/" + f + ".v",
      ]),
      content="",
    )
  }
  let args = (lib : String) => ["-boot", "-silent", "-Q", dir, "Lib", lib]
  inspect(ck_check(dir, args("Lib.A")), content="")
  inspect(ck_check(dir, args("Lib.I")), content="")
  // A: x : nat := ttt (a constant of type bin)
  inspect(ck_tamper(dir + "/A.vo", "library", "one", "ttt"), content="1")
  inspect(
    ck_check(dir, args("Lib.A")),
    content=(
      #|Fatal Error: Type error: ActualType
      #|[exit 129]
      #|
    ),
  )
  // I: W : tzz -> w (tzz : Type is not in Set)
  inspect(ck_tamper(dir + "/I.vo", "library", "tyy", "tzz"), content="1")
  inspect(
    ck_check(dir, args("Lib.I")),
    content=(
      #|Fatal Error: Error related to inductive types
      #|[exit 129]
      #|
    ),
  )
  // without a valid digest, the file is corrupted
  tc_compile([
    "-noinit",
    "-w",
    "-deprecated-exact-proof",
    "-R",
    dir,
    "Lib",
    dir + "/A.v",
  ])
  |> ignore
  inspect(
    ck_tamper(redigest=false, dir + "/A.vo", "library", "one", "ttt"),
    content="1",
  )
  inspect(
    ck_check(dir, args("Lib.A")),
    content=(
      #|Fatal Error: User error: Corrupted file "<dir>/A.vo"
      #|[exit 1]
      #|
    ),
  )
  // a dependency that changed after the compilation
  tc_compile([
    "-noinit",
    "-w",
    "-deprecated-exact-proof",
    "-R",
    dir,
    "Lib",
    dir + "/A.v",
  ])
  |> ignore
  tc_write(dir + "/B.v", ck_nat_bin + "Definition extra := O.\n")
  tc_compile([
    "-noinit",
    "-w",
    "-deprecated-exact-proof",
    "-R",
    dir,
    "Lib",
    dir + "/B.v",
  ])
  |> ignore
  inspect(
    ck_check(dir, args("Lib.A")),
    content=(
      #|Fatal Error: User error: Inconsistent assumptions over module Lib.B .
      #|[exit 1]
      #|
    ),
  )
  // a library segment that does not decode (with a valid digest)
  let segs = ck_segments(dir + "/B.vo").map(s => {
    if s.0 == "library" {
      (s.0, s.1[0:s.1.length() / 2].to_owned())
    } else {
      s
    }
  })
  @fs.write_bytes_to_file(dir + "/B.vo", vf_rebuild(segs))
  inspect(
    ck_check(dir, args("Lib.B")),
    content=(
      #|Fatal Error: Failure: Validation failed: premature end of segment. Please report at
      #|http://rocq-prover.org/bugs/.
      #|[exit 129]
      #|
    ),
  )
  // not a .vo file
  @fs.write_string_to_file(dir + "/B.vo", "not a vo file")
  inspect(
    ck_check(dir, args("Lib.B")),
    content=(
      #|Fatal Error: User error: File <dir>/B.vo
      #| has bad magic number 1852797984 (expected 1131376929). It is corrupted or
      #| was compiled with another version of Rocq.
      #|[exit 1]
      #|
    ),
  )
  // no such library
  inspect(
    ck_check(dir, args("Lib.Z")),
    content=(
      #|Fatal Error: User error: Cannot find library Lib.Z in loadpath.
      #|[exit 1]
      #|
    ),
  )
}

///|
test "check: library names are identifiers" {
  let dir = tc_tmpdir("check_ident")
  defer tc_rm_rf(dir)
  tc_write(dir + "/B.v", ck_nat_bin)
  inspect(tc_compile(["-noinit", "-R", dir, "Lib", dir + "/B.v"]), content="")
  @fs.write_bytes_to_file(dir + "/1x.vo", @fs.read_file_to_bytes(dir + "/B.vo"))
  let args = (lib : String) => ["-boot", "-silent", "-Q", dir, "Lib", lib]
  // the base name of a physical file
  inspect(
    ck_check(dir, args(dir + "/1x.vo")),
    content=(
      #|Fatal Error: User error: Invalid character '1' at beginning of identifier "1x".
      #|[exit 1]
      #|
    ),
  )
  // the base name of a logical name
  inspect(
    ck_check(dir, args("Lib.1x")),
    content=(
      #|Fatal Error: User error: Invalid character '1' at beginning of identifier "1x".
      #|[exit 1]
      #|
    ),
  )
  // its prefix
  inspect(
    ck_check(dir, args("1y.B")),
    content=(
      #|Fatal Error: User error: Invalid character '1' at beginning of identifier "1y".
      #|[exit 1]
      #|
    ),
  )
  inspect(
    ck_check(dir, args("Lib..B")),
    content=(
      #|Fatal Error: User error: The empty string is not an identifier.
      #|[exit 1]
      #|
    ),
  )
  // the logical name of -Q / -R
  inspect(
    ck_check(dir, ["-boot", "-silent", "-Q", dir, "Lib.1z", "Lib.1z.B"]),
    content=(
      #|Fatal Error: Error during initialization :User error: Invalid character '1' at beginning of identifier "1z".
      #|[exit 1]
      #|
    ),
  )
  inspect(
    ck_check(dir, ["-boot", "-silent", "-R", dir, "a..b", "a.b.B"]),
    content=(
      #|Fatal Error: Error during initialization :User error: The empty string is not an identifier.
      #|[exit 1]
      #|
    ),
  )
}
