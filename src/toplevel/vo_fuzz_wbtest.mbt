// Robustness of the reading of compiled libraries on a real .vo file: every
// truncation and many random byte changes of the file, and of each of its
// segments (with a valid digest, so that the decoders see the change), give
// a valid library or upstream's catchable errors (corrupted file, bad magic
// or version number), never an abort.

///|
/// A deterministic pseudo-random generator (64-bit LCG).
priv struct VfRng {
  mut state : UInt64
}

///|
fn VfRng::next(self : VfRng, bound : Int32) -> Int32 {
  self.state = self.state * 6364136223846793005UL + 1442695040888963407UL
  ((self.state >> 33) % bound.to_uint64()).to_int()
}

///|
/// Intern the library file [f] ([Library.intern_from_file], whose result
/// is an error for the noncritical errors): "ok" or the message of the
/// error.
fn vf_intern(f : String) -> String raise {
  match @vernac.Library::intern_from_file(f).0 {
    Ok(_) => "ok"
    Err(e) => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
}

///|
/// Whether [msg] is one of the errors of a malformed .vo file.
fn vf_expected(msg : String) -> Bool {
  msg == "ok" ||
  msg.contains("Try to rebuild it.") ||
  msg.contains("has bad magic number") ||
  msg.contains("has bad version number") ||
  // (a changed toolchain name in the summary)
  msg.contains(
    "Rocq object files need to be compiled with the same OCaml toolchain",
  )
}

///|
/// The .vo file of segments [segs] (name, data), in this order.
fn vf_rebuild(segs : Array[(String, Bytes)]) -> Bytes {
  let out = @lib.ObjFile::open_out()
  for s in segs {
    ignore(out.marshal_out_segment(s.0, s.1))
  }
  out.contents()
}

///|
test "vo files: truncations and byte changes give a library or a catchable error" {
  let dir = tc_tmpdir("fuzz")
  defer tc_rm_rf(dir)
  tc_write(
    dir + "/A.v",
    (
      #|Inductive nat : Set := O : nat | S : forall _ : nat, nat.
      #|Fixpoint plus (n m : nat) : nat := match n with O => m | S p => S (plus p m) end.
      #|Inductive eq (A : Type) (x : A) : forall _ : A, Prop := eq_refl : eq A x x.
      #|Lemma plus_O : forall n, eq nat (plus O n) n. Proof (fun n => eq_refl nat n).
      #|Module M. Definition two := S (S O). End M.
      #|Notation "x + y" := (plus x y) (at level 50, left associativity).
      #|Polymorphic Definition pid@{u} (A : Type@{u}) (a : A) := a.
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
      dir + "/A.v",
    ]),
    content="",
  )
  let file = dir + "/A.vo"
  let data = @fs.read_file_to_bytes(file)
  inspect(vf_intern(file), content="ok")
  let check = (bytes : Bytes) => {
    @fs.write_bytes_to_file(file, bytes)
    let msg = vf_intern(file)
    if !vf_expected(msg) {
      fail("unexpected error: " + msg)
    }
    msg
  }
  // 1. the file truncated at every offset
  for i in 0..<data.length() {
    let msg = check(data[0:i].to_owned())
    assert_true(msg != "ok")
  }
  let rng : VfRng = { state: 42UL, }
  // 2. random byte changes of the file (most are caught by the digests)
  for _ in 0..<2000 {
    let i = rng.next(data.length())
    let x = rng.next(256).to_byte()
    ignore(
      check(Bytes::makei(data.length(), j => if j == i { x } else { data[j] })),
    )
  }
  // 3. truncations and random byte changes of each segment, with a valid
  // digest: the decoders see them
  let ch = @lib.ObjFile::open_in(file~, data)
  let segs = ch.segments().map(s => (s.0, ch.get_segment(s.0).0))
  let decode_opaques = (b : Bytes) => {
    try {
      let _ : @vernac.OpaqueDisk = @clib.vo_of_bytes(b)
      "ok"
    } catch {
      @clib.VoDecodeError(s) => s
    }
  }
  for k, seg in segs {
    let (name, sdata) = seg
    let with_seg = (b : Bytes) => {
      let segs2 = segs.copy()
      segs2[k] = (name, b)
      vf_rebuild(segs2)
    }
    let step = if sdata.length() > 2000 { sdata.length() / 2000 } else { 1 }
    for i = 0; i < sdata.length(); i = i + step {
      let b = sdata[0:i].to_owned()
      let msg = check(with_seg(b))
      if name != "opaques" {
        assert_true(msg != "ok")
      } else {
        assert_true(decode_opaques(b) != "ok")
      }
    }
    let mut ok = 0
    for _ in 0..<1000 {
      let i = rng.next(sdata.length())
      let x = rng.next(256).to_byte()
      let b = Bytes::makei(sdata.length(), j => {
        if j == i {
          x
        } else {
          sdata[j]
        }
      })
      if check(with_seg(b)) == "ok" {
        ok += 1
      }
      if name == "opaques" {
        ignore(decode_opaques(b))
      }
    }
    ignore(ok)
  }
  // the original file is still a library
  inspect(check(data), content="ok")
}
