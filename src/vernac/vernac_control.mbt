// Port of vernac/vernacControl.ml (+ vernacControl.mli): the partial
// interpretation of the control flags of a command (Time, Instructions,
// Profile, Redirect, Timeout, AllocLimit, Fail, Succeed) and the option
// "Default Timeout".
//
// Deviations:
// - [control_entry] is [ControlEntry[S]] whose constructors are prefixed by
//   [E] ([EControlTime(duration~)], ..., [EControlFail(st~)]): the plain
//   names are the constructors of [Vernacexpr.control_flag_r].
// - [with_local_state] (a record with a polymorphic field
//   ['a. 'st0 -> (unit -> 'a) -> 'st * 'a]) is [WithLocalState[S0, S]],
//   whose function runs a [() -> Unit] thunk and returns the captured
//   state; the result of the computation is passed through a reference
//   ([vctl_run_with_local_state]), which is observably the same.
// - Timeouts: OCaml interrupts the command with a timer signal
//   ([Control.timeout]); here [Control.timeout] is cooperative (see
//   src/lib/control.mbt): the command is interrupted at the interruption
//   points of [Control.check_for_interrupt] only.
// - Allocation limits behave as upstream without memprof-limits
//   ([Memprof_coq.is_real_memprof = false]): the warning
//   "no-memprof-limits" (declared in lib/cWarnings.ml upstream, here) is
//   emitted and nothing is counted.
// - The parts of lib/system.ml used here are ported here: durations
//   ([SystemDuration]; [System.get_time] reads the clocks installed by the
//   toplevel with [set_system_time] (gettimeofday, getrusage); without
//   them the real time is [@env.now()] and the CPU times are 0),
//   [measure_duration], [fmt_transaction_result], instruction counts
//   (lib/instr.noperf.ml: [Instr.read_counter] is
//   [Error "not supported"]).
// - The parts of lib/newProfile.ml used by [Profile] are ported here
//   ([MiniJson], sums, [with_profiling], [Counters], [pptime], file header
//   and footer). The profiler itself ([NewProfile.init] / [profile] /
//   [finish] and its formatter output) is not ported (its instrumentation
//   is dropped everywhere in this port), so no event is ever produced;
//   [Counters.get] reads OCaml's [Gc.quick_stat] through Mltop's GC
//   statistics hook ([Mltop::set_gc_stat]).
// - Format's [%.3G], [%03.0f] and [%04x] conversions are written out
//   ([vctl_sprintf_g3], [vctl_sprintf_03_0f]); as C's [printf], [%.3G]
//   rounds the exact decimal value of the double, ties to even.

// ---------------------------------------------------------------------------
// System: durations and instruction counts

///|
/// [System.duration] (= [System.time]).
#derive(Eq, Debug)
pub(all) struct SystemDuration {
  real : Double
  user : Double
  system : Double
}

///|
/// [System.empty_duration]
let system_empty_duration : SystemDuration = {
  real: 0.0,
  user: 0.0,
  system: 0.0,
}

///|
/// The clocks of [System.get_time]: set by the toplevel (os_hooks.mbt:
/// [Unix.gettimeofday], [Unix.times]); by default the real time of
/// [@env.now()] and no CPU times.
let system_time_hook : Ref[() -> SystemDuration] = Ref(() => {
  real: @env.now().to_double() / 1000.0,
  user: 0.0,
  system: 0.0,
})

///|
pub fn set_system_time(f : () -> SystemDuration) -> Unit {
  system_time_hook.val = f
  @engine.set_system_time_clock(() => {
    let { real, user, system, .. } = f()
    { real, user, system, }
  })
}

///|
/// [System.get_time] (see the header).
pub fn system_get_time() -> SystemDuration {
  (system_time_hook.val)()
}

///|
/// [System.round]: keep only 3 significant digits.
fn system_round(f : Double) -> Double {
  (f * 1.0e3).floor() * 1.0e-3
}

///|
/// [System.duration_between]
fn system_duration_between(
  start~ : SystemDuration,
  stop~ : SystemDuration,
) -> SystemDuration {
  {
    real: stop.real - start.real,
    user: stop.user - start.user,
    system: stop.system - start.system,
  }
}

///|
/// [System.duration_add]
fn system_duration_add(
  t1 : SystemDuration,
  t2 : SystemDuration,
) -> SystemDuration {
  {
    real: t1.real + t2.real,
    user: t1.user + t2.user,
    system: t1.system + t2.system,
  }
}

///|
/// [System.fmt_duration]
fn system_fmt_duration(d : SystemDuration) -> @lib.Pp {
  @lib.real(system_round(d.real)) +
  @lib.str(" secs ") +
  @lib.str("(") +
  @lib.real(system_round(d.user)) +
  @lib.str("u") +
  @lib.str(",") +
  @lib.real(system_round(d.system)) +
  @lib.str("s") +
  @lib.str(")")
}

///|
/// [System.fmt_time_difference]
pub fn system_fmt_time_difference(
  start : SystemDuration,
  stop : SystemDuration,
) -> @lib.Pp {
  system_fmt_duration(system_duration_between(start~, stop~))
}

///|
/// [System.measure_duration f ()]
fn[A] system_measure_duration(
  f : () -> A raise,
) -> Result[(A, SystemDuration), (Error, SystemDuration)] {
  let start = system_get_time()
  let y = f() catch {
    e => {
      let stop = system_get_time()
      return Err((e, system_duration_between(start~, stop~)))
    }
  }
  let stop = system_get_time()
  Ok((y, system_duration_between(start~, stop~)))
}

///|
/// [System.fmt_transaction_result]
fn[A] system_fmt_transaction_result(
  x : Result[(A, SystemDuration), (Error, SystemDuration)],
) -> @lib.Pp {
  let (msg, msg2, duration) = match x {
    Ok((_, duration)) => ("Finished transaction in ", " (successful)", duration)
    Err((_, duration)) =>
      ("Finished failing transaction in ", " (failure)", duration)
  }
  @lib.str(msg) + system_fmt_duration(duration) + @lib.str(msg2)
}

///|
/// [System.instruction_count]
pub type SystemInstructionCount = Result[Int64, String]

///|
/// [Instr.read_counter] (lib/instr.noperf.ml).
fn instr_read_counter() -> SystemInstructionCount {
  Err("not supported")
}

///|
/// [System.instruction_count_add]
fn system_instruction_count_add(
  c1 : SystemInstructionCount,
  c2 : SystemInstructionCount,
) -> SystemInstructionCount {
  match (c1, c2) {
    (Ok(i1), Ok(i2)) => Ok(i1 + i2)
    (Err(_), _) => c1
    (_, Err(_)) => c2
  }
}

///|
/// [System.instructions_between]
fn system_instructions_between(
  c_start~ : SystemInstructionCount,
  c_end~ : SystemInstructionCount,
) -> SystemInstructionCount {
  match (c_start, c_end) {
    (Err(_), _) => c_start
    (_, Err(_)) => c_end
    (Ok(c0), Ok(c1)) => Ok(c1 - c0)
  }
}

///|
/// [System.count_instructions f ()]
fn[A] system_count_instructions(
  f : () -> A raise,
) -> Result[(A, SystemInstructionCount), (Error, SystemInstructionCount)] {
  let c_start = instr_read_counter()
  let y = f() catch {
    e => {
      let c_end = instr_read_counter()
      return Err((e, system_instructions_between(c_start~, c_end~)))
    }
  }
  let c_end = instr_read_counter()
  Ok((y, system_instructions_between(c_start~, c_end~)))
}

///|
/// [System.fmt_instructions_result]
fn[A] system_fmt_instructions_result(
  r : Result[(A, SystemInstructionCount), (Error, SystemInstructionCount)],
) -> @lib.Pp {
  let (failing, count, status) = match r {
    Ok((_, count)) => ("", count, " (successful)")
    Err((_, count)) => ("failing ", count, " (failure)")
  }
  match count {
    Ok(i) =>
      @lib.str("Finished ") +
      @lib.str(failing) +
      @lib.str("transaction in ") +
      @lib.int64(i) +
      @lib.str(" instructions") +
      @lib.str(status)
    Err(m) =>
      @lib.str("Finished ") +
      @lib.str(failing) +
      @lib.str("transaction with instruction count error \"") +
      @lib.str(m) +
      @lib.str("\"") +
      @lib.str(status)
  }
}

// ---------------------------------------------------------------------------
// NewProfile (the parts used by Profile)

///|
/// [Printf.sprintf "%03.0f" x] for [x >= 0]: rounded to the nearest
/// integer (ties to even), at least 3 digits.
fn vctl_sprintf_03_0f(x : Double) -> String {
  let f = x.floor()
  let d = x - f
  let r = if d > 0.5 {
    f + 1.0
  } else if d < 0.5 {
    f
  } else if (f * 0.5).floor() * 2.0 == f {
    f
  } else {
    f + 1.0
  }
  let s = r.to_int64().to_string()
  if s.length() < 3 {
    "0".repeat(3 - s.length()) + s
  } else {
    s
  }
}

///|
/// Remove the trailing zeros (and the dot) of the fractional part of a
/// decimal number, as [%G] does.
fn vctl_strip_trailing_zeros(s : String) -> String {
  if !s.contains(".") {
    return s
  }
  let mut n = s.length()
  while n > 0 && s[n - 1] == '0' {
    n = n - 1
  }
  if n > 0 && s[n - 1] == '.' {
    n = n - 1
  }
  s.unsafe_substring(start=0, end=n)
}

///|
/// The digits of a non-negative integer value [r] with [dec] decimals
/// ([r / 10^dec]).
fn vctl_fixed(r : Int64, dec : Int32) -> String {
  let s = r.to_string()
  if dec <= 0 {
    return s
  }
  let s = if s.length() <= dec {
    "0".repeat(dec - s.length() + 1) + s
  } else {
    s
  }
  let k = s.length() - dec
  s.unsafe_substring(start=0, end=k) +
  "." +
  s.unsafe_substring(start=k, end=s.length())
}

///|
/// The exact decimal expansion of a finite [a >= 0]: [(n, scale)] with
/// [a = n / 10^scale].
fn vctl_exact_decimal(a : Double) -> (@bigint.BigInt, Int32) {
  let bits = a.reinterpret_as_uint64()
  let biased = ((bits >> 52) & 0x7FFUL).to_int()
  let frac = bits & ((1UL << 52) - 1UL)
  let (m, k) = if biased == 0 {
    (frac, -1074)
  } else {
    (frac | (1UL << 52), biased - 1075)
  }
  let m = @bigint.BigInt::from_uint64(m)
  if k >= 0 {
    (m * @bigint.BigInt::from_int(2).pow(@bigint.BigInt::from_int(k)), 0)
  } else {
    (m * @bigint.BigInt::from_int(5).pow(@bigint.BigInt::from_int(-k)), -k)
  }
}

///|
/// [Printf.sprintf "%.3G" x]: the exact value of [x] rounded to 3
/// significant digits, ties to even (as C's [printf]).
fn vctl_sprintf_g3(x : Double) -> String {
  if x.is_nan() {
    return "NAN"
  }
  if x.is_inf() {
    return if x > 0.0 { "INF" } else { "-INF" }
  }
  let sign = if x < 0.0 || (x == 0.0 && 1.0 / x < 0.0) { "-" } else { "" }
  if x == 0.0 {
    return sign + "0"
  }
  let (n, scale) = vctl_exact_decimal(x.abs())
  let digits = n.to_string()
  let len = digits.length()
  // the decimal exponent of the first digit
  let mut e = len - 1 - scale
  // 3 significant digits: r in [100, 1000)
  let mut r = if len <= 3 {
    @string.parse_int64(digits + "0".repeat(3 - len)) catch {
      _ => abort("sprintf_g3")
    }
  } else {
    let head = @string.parse_int64(digits.unsafe_substring(start=0, end=3)) catch {
      _ => abort("sprintf_g3")
    }
    let c = digits[3]
    let rest_nonzero = digits
      .unsafe_substring(start=4, end=len)
      .iter()
      .any(ch => ch != '0')
    let up = if c > '5' {
      true
    } else if c < '5' {
      false
    } else if rest_nonzero {
      true
    } else {
      head % 2L == 1L
    }
    if up {
      head + 1L
    } else {
      head
    }
  }
  if r >= 1000L {
    r = r / 10L
    e = e + 1
  }
  if e < -4 || e >= 3 {
    let mant = vctl_strip_trailing_zeros(vctl_fixed(r, 2))
    let es = e.abs().to_string()
    let es = if es.length() < 2 { "0" + es } else { es }
    sign + mant + "E" + (if e < 0 { "-" } else { "+" }) + es
  } else {
    // fixed notation with 2 - e decimals
    let dec = 2 - e
    sign + vctl_strip_trailing_zeros(vctl_fixed(r, dec))
  }
}

///|
/// [NewProfile.MiniJson.t]
priv enum VctlMiniJson {
  Intlit(String)
  JString(String)
  Assoc(Array[(String, VctlMiniJson)])
  JList(Array[VctlMiniJson])
}

///|
/// [MiniJson.prstring]
fn vctl_json_prstring(b : StringBuilder, s : String) -> Unit {
  let buf = StringBuilder()
  for c in s {
    match c {
      '"' => buf.write_string("\\\"")
      '\\' => buf.write_string("\\\\")
      '\b' => buf.write_string("\\b")
      '\u{0C}' => buf.write_string("\\f")
      '\n' => buf.write_string("\\n")
      '\r' => buf.write_string("\\r")
      '\t' => buf.write_string("\\t")
      c if c.to_int() <= 0x1F || c.to_int() == 0x7F => {
        let h = c.to_int().to_string(radix=16)
        buf.write_string("\\u" + "0".repeat(4 - h.length()) + h)
      }
      c => buf.write_char(c)
    }
  }
  b.write_string("\"" + buf.to_string() + "\"")
}

///|
/// [MiniJson.pr]
fn vctl_json_pr(b : StringBuilder, j : VctlMiniJson) -> Unit {
  match j {
    JString(s) => vctl_json_prstring(b, s)
    Intlit(s) => b.write_string(s)
    Assoc(elts) => {
      b.write_string("{ ")
      for i, e in elts {
        vctl_json_prstring(b, e.0)
        b.write_string(": ")
        vctl_json_pr(b, e.1)
        if i + 1 < elts.length() {
          b.write_string(", ")
        }
      }
      b.write_string(" }")
    }
    JList(elts) => {
      b.write_string("[\n")
      for i, e in elts {
        vctl_json_pr(b, e)
        if i + 1 < elts.length() {
          b.write_string(",\n")
        }
      }
      b.write_string("\n]")
    }
  }
}

///|
/// [NewProfile.sums]: timings for sub-events (how long each took and how
/// many times it was called), a [CString.Map].
type VctlSums = @sorted_map.SortedMap[String, (Double, Int32)]

///|
/// [CString.Map.bindings sums] (OCaml's string order).
fn vctl_sums_bindings(sums : VctlSums) -> Array[(String, (Double, Int32))] {
  let l = []
  for k, v in sums {
    l.push((k, v))
  }
  l.sort_by((a, b) => @clib.CString::compare(a.0, b.0))
  l
}

///|
/// [NewProfile.sums_union]
fn vctl_sums_union(a : VctlSums, b : VctlSums) -> VctlSums {
  let mut r = a
  for k, v in b {
    let v = match a.get(k) {
      Some((l, cnt)) => (l + v.0, cnt + v.1)
      None => v
    }
    r = r.insert(k, v)
  }
  r
}

///|
/// [NewProfile.Counters.t]
priv struct VctlCounters {
  major_words : Double
  minor_words : Double
  major_collections : Int32
  minor_collections : Int32
  heap_words : Int32
  instr : SystemInstructionCount
}

///|
/// [Counters.zero]
let vctl_counters_zero : VctlCounters = {
  major_words: 0.0,
  minor_words: 0.0,
  major_collections: 0,
  minor_collections: 0,
  heap_words: 0,
  instr: Ok(0L),
}

///|
/// [Counters.get]
fn vctl_counters_get() -> VctlCounters {
  let gc = (mltop_gc_stat.val)()
  {
    major_words: gc.major_words,
    minor_words: gc.minor_words,
    major_collections: gc.major_collections,
    minor_collections: gc.minor_collections,
    heap_words: gc.heap_words,
    instr: instr_read_counter(),
  }
}

///|
/// [Counters.(+)]
fn vctl_counters_add(a : VctlCounters, b : VctlCounters) -> VctlCounters {
  {
    major_words: a.major_words + b.major_words,
    minor_words: a.minor_words + b.minor_words,
    major_collections: a.major_collections + b.major_collections,
    minor_collections: a.minor_collections + b.minor_collections,
    heap_words: if a.heap_words > b.heap_words {
      a.heap_words
    } else {
      b.heap_words
    },
    instr: system_instruction_count_add(a.instr, b.instr),
  }
}

///|
/// [Counters.(-) b a]
fn vctl_counters_sub(b : VctlCounters, a : VctlCounters) -> VctlCounters {
  {
    major_words: b.major_words - a.major_words,
    minor_words: b.minor_words - a.minor_words,
    major_collections: b.major_collections - a.major_collections,
    minor_collections: b.minor_collections - a.minor_collections,
    heap_words: b.heap_words,
    instr: system_instructions_between(c_start=a.instr, c_end=b.instr),
  }
}

///|
/// [Counters.print]
fn vctl_counters_print(x : VctlCounters) -> @lib.Pp {
  let ppw = (diff : Double) => @lib.str(vctl_sprintf_g3(diff) + " words")
  let l = [
    @lib.str("major words:") + @lib.spc() + ppw(x.major_words),
    @lib.str("minor words:") + @lib.spc() + ppw(x.minor_words),
    @lib.str("major collections:") + @lib.spc() + @lib.int(x.major_collections),
    @lib.str("minor collections:") + @lib.spc() + @lib.int(x.minor_collections),
    @lib.str("max heap size:") + @lib.spc() + ppw(x.heap_words.to_double()),
  ]
  match x.instr {
    Ok(count) =>
      l.push(
        @lib.str("instructions:") + @lib.spc() + @lib.str(count.to_string()),
      )
    Err(_) => ()
  }
  @lib.v(0, @lib.prlist_with_sep(@lib.spc, x => @lib.hov(0, x), @list.List(l)))
}

///|
/// [NewProfile.accu] (without the formatter output of [NewProfile.init],
/// see the header).
priv struct VctlProfAccu {
  accumulate : Ref[@list.List[VctlMiniJson]]
  mut sums : @list.List[(Double, VctlSums)]
}

///|
/// [NewProfile.accu]
let vctl_prof_accu : Ref[VctlProfAccu?] = Ref(None)

///|
/// [NewProfile.insert_sums]
fn vctl_insert_sums(accu : VctlProfAccu, sums : VctlSums) -> Unit {
  match accu.sums {
    Empty => abort("NewProfile.insert_sums")
    More((start, sums1), tail=rest) =>
      accu.sums = rest.prepend((start, vctl_sums_union(sums, sums1)))
  }
}

///|
/// [NewProfile.with_profiling f]: runs [f] with profiling active and
/// returns the produced events and sum times of subevents.
fn[A] vctl_with_profiling(
  f : () -> A raise,
) -> (@list.List[VctlMiniJson], VctlSums, A) raise {
  let out : Ref[@list.List[VctlMiniJson]] = Ref(@list.List([]))
  let old_accu = vctl_prof_accu.val
  let this_accu : VctlProfAccu = {
    accumulate: out,
    sums: @list.List([(0.0, @sorted_map.SortedMap::empty())]),
  }
  let fin = () => {
    let out = out.val.rev()
    let sums = match this_accu.sums {
      More((_, x), tail=Empty) => x
      _ => abort("NewProfile.with_profiling")
    }
    vctl_prof_accu.val = old_accu
    match old_accu {
      None => ()
      Some(accu) => {
        accu.accumulate.val = out.rev_concat(accu.accumulate.val)
        vctl_insert_sums(accu, sums)
      }
    }
    (out, sums)
  }
  vctl_prof_accu.val = Some(this_accu)
  errdefer ignore(fin())
  let v = f()
  let (out, sums) = fin()
  (out, sums, v)
}

///|
/// [NewProfile.pptime]: a time given in seconds using smaller units as
/// needed.
fn vctl_pptime(t : Double) -> String {
  vctl_pptime_units(t, @list.List(["s", "ms", "us", "ns"]))
}

///|
fn vctl_pptime_units(t : Double, units : @list.List[String]) -> String {
  match units {
    Empty => abort("NewProfile.pptime")
    More(unit, tail=Empty) =>
      if t >= 1.0 {
        vctl_sprintf_03_0f(t) + unit
      } else {
        "0" + unit
      }
    More(unit, tail=More(nextunit, ..) as rest) =>
      // float t is time in [unit]
      if t >= 1.0 {
        let r = t * 1000.0 % 1000.0
        vctl_sprintf_03_0f(t) + unit + " " + vctl_sprintf_03_0f(r) + nextunit
      } else {
        vctl_pptime_units(t * 1000.0, rest)
      }
  }
}

///|
/// [NewProfile.format_header]
let vctl_profile_header : String = "{ \"traceEvents\": [\n"

///|
/// [NewProfile.format_footer] ([@.] ends the line and flushes).
let vctl_profile_footer : String = "],\n\"displayTimeUnit\": \"us\" }\n"

// ---------------------------------------------------------------------------
// VernacControl

///|
/// [profile_state]
priv struct VctlProfileState {
  events : @list.List[@list.List[VctlMiniJson]]
  sums : VctlSums
  counters : VctlCounters
}

///|
/// [empty_profstate]
fn vctl_empty_profstate() -> VctlProfileState {
  {
    events: @list.List([]),
    sums: @sorted_map.SortedMap::empty(),
    counters: vctl_counters_zero,
  }
}

///|
/// [VernacControl.control_entry]: partially interpreted control flags.
///
/// [EControlTime(duration~)] means "Time" where the partial interpretation
/// has already taken [duration]. In [EControlRedirect], [truncate] tells
/// whether we should truncate the file before printing (ie [false] if not
/// the first phase). [EControlFail(st~)] means "Fail" where the partial
/// interpretation did not fail and produced state [st].
/// [EControlSucceed(st~)] means "Succeed" where the partial interpretation
/// succeeded and produced state [st].
enum ControlEntry[S] {
  EControlTime(duration~ : SystemDuration)
  EControlInstructions(instructions~ : SystemInstructionCount)
  EControlProfile(to_file~ : String?, profstate~ : VctlProfileState)
  EControlRedirect(fname~ : String, truncate~ : Bool)
  EControlTimeout(remaining~ : Double)
  /// [Control.kilowords] are [Int64]s
  EControlAllocLimit(remaining~ : Int64, allocated~ : Int64)
  EControlFail(st~ : S)
  EControlSucceed(st~ : S)
}

///|
/// [VernacControl.control_entries]
pub type ControlEntries[S] = @list.List[ControlEntry[S]]

///|
fn vctl_check_timeout_f(n : Double) -> Unit raise {
  if n <= 0.0 {
    @lib.CErrors::user_err(@lib.str("Timeout must be > 0."))
  }
}

///|
/// [with_measure measure add fmt flag init f]
fn[D, A, S] vctl_with_measure(
  measure : (() -> A raise) -> Result[(A, D), (Error, D)],
  add : (D, D) -> D,
  fmt : (Result[(A, D), (Error, D)]) -> @lib.Pp raise,
  flag : (D) -> ControlEntry[S],
  init : D,
  f : () -> A raise,
) -> (ControlEntry[S], A)? raise {
  let result = measure(f)
  let result = match result {
    Ok((v, d)) => Ok((v, add(init, d)))
    Err((e, d)) => Err((e, add(init, d)))
  }
  match result {
    Ok((v, result)) => Some((flag(result), v))
    Err((e, _)) => {
      @lib.Feedback::msg_notice(fmt(result))
      raise e
    }
  }
}

///|
/// [measure_profile f ()]
fn[A] vctl_measure_profile(
  f : () -> A raise,
) -> Result[(A, VctlProfileState), (Error, VctlProfileState)] {
  let start_cnt = vctl_counters_get()
  let (events, sums, v) = vctl_with_profiling(() => vctl_capture(f)) catch {
    _ => abort("NewProfile.with_profiling")
  }
  let counters = vctl_counters_sub(vctl_counters_get(), start_cnt)
  // the events of this run (a [MiniJson.t list profile_state_gen]) are
  // represented as a one-element list of lists
  let prof = { events: @list.List([events]), sums, counters, }
  match v {
    Ok(v) => Ok((v, prof))
    Err(e) => Err((e, prof))
  }
}

///|
/// [try Ok (f ()) with e -> Error (Exninfo.capture e)]
fn[A] vctl_capture(f : () -> A raise) -> Result[A, Error] {
  Ok(f()) catch {
    e => Err(e)
  }
}

///|
/// [add_profile a b]
fn vctl_add_profile(
  a : VctlProfileState,
  b : VctlProfileState,
) -> VctlProfileState {
  {
    events: if vctl_events_is_empty(b.events) {
      a.events
    } else {
      a.events.prepend(vctl_flatten_events(b.events))
    },
    sums: vctl_sums_union(a.sums, b.sums),
    counters: vctl_counters_add(a.counters, b.counters),
  }
}

///|
/// The events of one run, as produced by [measure_profile].
fn vctl_flatten_events(
  l : @list.List[@list.List[VctlMiniJson]],
) -> @list.List[VctlMiniJson] {
  match l {
    More(x, tail=Empty) => x
    _ => abort("VernacControl.add_profile")
  }
}

///|
/// [CList.is_empty b.events] where [b.events] are the events of one run.
fn vctl_events_is_empty(l : @list.List[@list.List[VctlMiniJson]]) -> Bool {
  match l {
    More(x, tail=Empty) => x.is_empty()
    _ => l.is_empty()
  }
}

///|
/// [fmt_profiling counters sums]
fn vctl_fmt_profiling(counters : VctlCounters, sums : VctlSums) -> @lib.Pp {
  let sums = vctl_sums_bindings(sums)
  // List.sort is stable: insertion sort by decreasing time
  let sorted : Array[(String, (Double, Int32))] = []
  for x in sums {
    let mut i = sorted.length()
    while i > 0 && sorted[i - 1].1.0 < x.1.0 {
      i = i - 1
    }
    sorted.insert(i, x)
  }
  let longest = sorted.fold(init=0, (longest, x) => {
    let n = @clib.CString::byte_length(x.0)
    if longest > n {
      longest
    } else {
      n
    }
  })
  let pr_one = (x : (String, (Double, Int32))) => {
    let (name, (time, cnt)) = x
    @lib.hov(
      1,
      @lib.str(name) +
      @lib.str(":") +
      @lib.brk(1 + longest - @clib.CString::byte_length(name), 0) +
      @lib.str(vctl_pptime(time)) +
      @lib.pr_comma() +
      @lib.int(cnt) +
      @lib.str(" calls"),
    )
  }
  @lib.v(
    0,
    vctl_counters_print(counters) +
    @lib.spc() +
    @lib.spc() +
    @lib.prlist_with_sep(@lib.spc, pr_one, @list.List(sorted)),
  )
}

///|
/// [output_events fmt events]: comma and newline separated events given as
/// a list of nonempty lists. The last event is not followed by a comma.
fn vctl_output_events(
  b : StringBuilder,
  l : @list.List[@list.List[VctlMiniJson]],
) -> Unit {
  match l {
    Empty => ()
    More(More(last, tail=Empty), tail=Empty) => {
      vctl_json_pr(b, last)
      b.write_string("\n")
    }
    More(Empty, ..) => abort("VernacControl.output_events")
    More(More(current, tail=next), tail=rest) => {
      vctl_json_pr(b, current)
      b.write_string(",\n")
      match next {
        Empty => vctl_output_events(b, rest)
        More(_) => vctl_output_events(b, rest.prepend(next))
      }
    }
  }
}

///|
/// [fmt_profile to_file v]
fn[A] vctl_fmt_profile(
  to_file : String?,
  v : Result[(A, VctlProfileState), (Error, VctlProfileState)],
) -> @lib.Pp raise {
  let { events, sums, counters, } = match v {
    Ok((_, x)) => x
    Err((_, x)) => x
  }
  match to_file {
    None => ()
    Some(to_file) => {
      let to_file = system_get_output_path(to_file + ".json")
      let f = system_open_out(to_file, truncate=true)
      let b = StringBuilder()
      b.write_string(vctl_profile_header)
      vctl_output_events(b, events)
      b.write_string(vctl_profile_footer)
      (f.output_string)(b.to_string())
      (f.flush)()
      (f.close)()
    }
  }
  vctl_fmt_profiling(counters, sums)
}

///|
/// [VernacControl.CmdTimeout]: do not reuse [Control.Timeout]: once we hit
/// the timeout handler the exn becomes a regular, noncritical error.
pub(all) suberror CmdTimeout

///|
/// [AllocLimit]
pub(all) suberror AllocLimit

///|
fn init_vernac_control_1() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      CmdTimeout => Some(@lib.str("Timeout!"))
      _ => None
    }
  })
  @lib.CErrors::register_handler(e => {
    match e {
      AllocLimit => Some(@lib.str("Allocation limit exceeded."))
      _ => None
    }
  })
}

///|
/// [with_timeout ~timeout:n f] (see the header).
fn[A, S] vctl_with_timeout(
  timeout~ : Double,
  f : () -> A raise,
) -> (ControlEntry[S], A)? raise {
  let n = timeout
  vctl_check_timeout_f(n)
  let start = @env.now().to_double() / 1000.0
  let v = match @lib.Control::timeout(n, f) {
    Err(_) => raise CmdTimeout
    Ok(v) => v
  }
  let stop = @env.now().to_double() / 1000.0
  let remaining = n - (stop - start)
  if remaining <= 0.0 {
    raise CmdTimeout
  } else {
    Some((EControlTimeout(remaining~), v))
  }
}

///|
/// [CWarnings.warn_no_memprof]
let vctl_warn_no_memprof : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="no-memprof-limits",
  category=@lib.CoreCategories::vernacular(),
  _ => {
    @lib.str(
      "Allocation limit ignored: memprof-limits was not installed when Rocq was compiled.",
    )
  },
)

///|
/// [Memprof_coq.is_real_memprof]
let vctl_is_real_memprof : Bool = false

///|
/// [with_alloc_limit ~limit ~allocated f]
fn[A, S] vctl_with_alloc_limit(
  limit~ : Int64,
  allocated~ : Int64,
  f : () -> A raise,
) -> (ControlEntry[S], A)? raise {
  if limit <= 0L {
    @lib.CErrors::user_err(@lib.str("Alloc limit must be > 0."))
  }
  if !vctl_is_real_memprof {
    vctl_warn_no_memprof.warn(())
  }
  // [Control.alloc_limit limit f ()] without memprof-limits:
  // [Ok (f (), 0)]
  let v = f()
  let alloc = 0L
  let remaining = limit - alloc
  // can remaining <= 0 actually happen? not sure
  if remaining <= 0L {
    raise AllocLimit
  }
  let allocated = allocated + alloc
  Some((EControlAllocLimit(remaining~, allocated~), v))
}

///|
/// [fmt_allocated allocated]
fn vctl_fmt_allocated(allocated : Int64) -> @lib.Pp {
  // XXX print a few more digits for low Mw allocated?
  let alloc = if allocated >= 1000L {
    @lib.int64(allocated / 1000L) + @lib.str("Mw.")
  } else {
    @lib.int64(allocated) + @lib.str("kw.")
  }
  @lib.seq([
    @lib.str("Succeeded without reaching the allocation limit"),
    @lib.brk(1, 0),
    @lib.str("(estimated "),
    alloc,
    @lib.str(" allocated)."),
  ])
}

///|
/// [real_error_loc ~cmdloc ~eloc]
fn vctl_real_error_loc(cmdloc~ : @lib.Loc?, eloc~ : @lib.Loc?) -> @lib.Loc? {
  if @lib.Loc::finer(eloc, cmdloc) {
    eloc
  } else {
    cmdloc
  }
}

///|
/// The first [with_fail f]: [Err(x)] when [f] succeeds with [x],
/// [Ok((loc, msg))] when it fails (restoring the state is the caller's
/// responsibility).
fn[A] vctl_with_fail_run(
  f : () -> A raise,
) -> Result[(@lib.Loc?, @lib.Pp), A] raise {
  let x = f() catch {
    e => {
      // The error has to be printed in the failing state
      // Don't catch async exceptions, don't turn anomalies into successes
      if @lib.CErrors::is_async(e) || @lib.CErrors::is_sync_anomaly(e) {
        raise e
      }
      return Ok((@lib.Loc::get_loc(e), @lib.CErrors::print(e)))
    }
  }
  Err(x)
}

///|
/// [VernacControl.with_local_state]: [with_local_state state0 f] should
/// run [f] with [state0] installed, capture the state produced by running
/// [f] and revert the global state afterwards (see the header).
pub struct WithLocalState[S0, S] {
  with_local_state : (S0, () -> Unit raise) -> S raise
}

///|
/// Make a [with_local_state] record.
pub fn[S0, S] WithLocalState::WithLocalState(
  f : (S0, () -> Unit raise) -> S raise,
) -> WithLocalState[S0, S] {
  { with_local_state: f, }
}

///|
/// [with_local_state.with_local_state st0 f]
fn[S0, S, A] vctl_run_with_local_state(
  w : WithLocalState[S0, S],
  st0 : S0,
  f : () -> A raise,
) -> (S, A) raise {
  let r : Ref[A?] = Ref(None)
  let st = (w.with_local_state)(st0, () => r.val = Some(f()))
  match r.val {
    Some(v) => (st, v)
    None => abort("VernacControl.with_local_state: the computation did not run")
  }
}

///|
/// [VernacControl.trivial_state]
pub fn trivial_state() -> WithLocalState[Unit, Unit] {
  { with_local_state: (_, f) => f(), }
}

///|
/// [with_fail ~loc ~with_local_state st0 f]
fn[S0, S, A] vctl_with_fail(
  loc~ : @lib.Loc?,
  with_local_state~ : WithLocalState[S0, S],
  st0 : S0,
  f : () -> A raise,
) -> (ControlEntry[S], A)? raise {
  let (transient_st, res) = vctl_run_with_local_state(with_local_state, st0, () => {
    vctl_with_fail_run(f)
  })
  match res {
    Err(v) => Some((EControlFail(st=transient_st), v))
    Ok((eloc, msg)) => {
      let loc = if @lib.test_mode.val {
        vctl_real_error_loc(cmdloc=loc, eloc~)
      } else {
        None
      }
      if !@lib.quiet.val || @lib.test_mode.val {
        @lib.Feedback::msg_notice(
          loc?,
          @lib.str("The command has indeed failed with message:") +
          @lib.fnl() +
          msg,
        )
      }
      None
    }
  }
}

///|
/// [with_succeed ~with_local_state st0 f]
fn[S0, S, A] vctl_with_succeed(
  with_local_state~ : WithLocalState[S0, S],
  st0 : S0,
  f : () -> A raise,
) -> (ControlEntry[S], A)? raise {
  let (transient_st, v) = vctl_run_with_local_state(with_local_state, st0, f)
  Some((EControlSucceed(st=transient_st), v))
}

///|
/// [under_one_control ~loc ~with_local_state control f]
fn[S0, S, A] vctl_under_one_control(
  loc~ : @lib.Loc?,
  with_local_state~ : WithLocalState[S0, S],
  control : ControlEntry[S0],
  f : () -> A raise,
) -> (ControlEntry[S], A)? raise {
  match control {
    EControlTime(duration~) =>
      vctl_with_measure(
        system_measure_duration,
        system_duration_add,
        r => system_fmt_transaction_result(r),
        duration => EControlTime(duration~),
        duration,
        f,
      )
    EControlInstructions(instructions~) =>
      vctl_with_measure(
        system_count_instructions,
        system_instruction_count_add,
        r => system_fmt_instructions_result(r),
        instructions => EControlInstructions(instructions~),
        instructions,
        f,
      )
    EControlProfile(to_file~, profstate~) =>
      vctl_with_measure(
        vctl_measure_profile,
        vctl_add_profile,
        v => vctl_fmt_profile(to_file, v),
        profstate => EControlProfile(to_file~, profstate~),
        profstate,
        f,
      )
    EControlRedirect(fname~, truncate~) => {
      let v = with_output_to_file(truncate~, fname, _ => f(), ())
      Some((EControlRedirect(fname~, truncate=false), v))
    }
    EControlTimeout(remaining~) => vctl_with_timeout(timeout=remaining, f)
    EControlAllocLimit(remaining~, allocated~) =>
      vctl_with_alloc_limit(limit=remaining, allocated~, f)
    EControlFail(st~) => vctl_with_fail(loc~, with_local_state~, st, f)
    EControlSucceed(st~) => vctl_with_succeed(with_local_state~, st, f)
  }
}

///|
/// [VernacControl.under_control ~loc ~with_local_state control ~noop f]:
/// runs [f ()] in the context given by the [control]. If the [control]
/// causes execution to end with no more work to be done and no error (eg
/// [Fail] when [f] raised an exception) then [noop] is returned.
pub fn[S0, S, B] under_control(
  loc~ : @lib.Loc?,
  with_local_state~ : WithLocalState[S0, S],
  controls : ControlEntries[S0],
  noop~ : B,
  f : () -> B raise,
) -> (ControlEntries[S], B) raise {
  match controls {
    Empty => (@list.List([]), f())
    More(control, tail=rest) => {
      let f = () => under_control(loc~, with_local_state~, rest, noop~, f)
      match vctl_under_one_control(loc~, with_local_state~, control, f) {
        Some((control, (rest, v))) => (rest.prepend(control), v)
        None => (@list.List([]), noop)
      }
    }
  }
}

///|
/// [ignore_state]
fn[S0] vctl_ignore_state() -> WithLocalState[S0, Unit] {
  { with_local_state: (_, f) => f(), }
}

///|
/// [VernacControl.after_last_phase ~loc controls]: print any final
/// messages (eg from [Time]) and raise final exceptions (eg from [Fail]
/// when the command did not fail). The returned boolean tells if we should
/// be noop ([Fail] where the command failed or [Succeed] where it
/// succeeded).
pub fn[S] after_last_phase(
  loc~ : @lib.Loc?,
  controls : ControlEntries[S],
) -> Bool raise {
  match controls {
    Empty => false
    More(control, tail=rest) => {
      // don't match on [control] before processing [rest]: correctly
      // handle eg [Fail Fail].
      let rest = () => after_last_phase(loc~, rest)
      match
        vctl_under_one_control(
          loc~,
          with_local_state=vctl_ignore_state(),
          control,
          rest,
        ) {
        None => true
        Some((control, noop)) =>
          match control {
            EControlTime(duration~) => {
              @lib.Feedback::msg_notice(
                system_fmt_transaction_result(Ok(((), duration))),
              )
              noop
            }
            EControlInstructions(instructions~) => {
              @lib.Feedback::msg_notice(
                system_fmt_instructions_result(Ok(((), instructions))),
              )
              noop
            }
            EControlProfile(to_file~, profstate~) => {
              @lib.Feedback::msg_notice(
                vctl_fmt_profile(to_file, Ok(((), profstate))),
              )
              noop
            }
            EControlRedirect(..) => noop
            EControlTimeout(..) => noop
            EControlAllocLimit(remaining=_, allocated~) => {
              @lib.Feedback::msg_notice(vctl_fmt_allocated(allocated))
              noop
            }
            EControlFail(..) =>
              @lib.CErrors::user_err(@lib.str("The command has not failed!"))
            EControlSucceed(..) => true
          }
      }
    }
  }
}

///|
/// [default_timeout]: a global default timeout, controlled by option
/// "Set Default Timeout n". Use "Unset Default Timeout" to deactivate it.
let vctl_default_timeout : Ref[Int32?] = Ref(None)

///|
/// [check_timeout n]
fn vctl_check_timeout(n : Int32) -> Unit raise {
  if n <= 0 {
    @lib.CErrors::user_err(@lib.str("Timeout must be > 0."))
  }
}

///|
fn init_vernac_control_2() -> Unit {
  @library.declare_int_option({
    optstage: Synterp,
    optdepr: None,
    optkey: ["Default", "Timeout"],
    optread: () => vctl_default_timeout.val,
    optwrite: n => {
      match n {
        Some(n) => vctl_check_timeout(n)
        None => ()
      }
      vctl_default_timeout.val = n
    },
  }) catch {
    e =>
      abort("VernacControl: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
  }
}

///|
/// [has_timeout ctrl]
fn vctl_has_timeout(ctrl : @list.List[ControlFlag]) -> Bool {
  ctrl.iter().any(c => c.v is ControlTimeout(_))
}

///|
/// [add_default_timeout control]
fn vctl_add_default_timeout(
  control : @list.List[ControlFlag],
) -> @list.List[ControlFlag] {
  match vctl_default_timeout.val {
    None => control
    Some(n) =>
      if vctl_has_timeout(control) {
        control
      } else {
        control.prepend(@lib.CAst::make(ControlTimeout(n)))
      }
  }
}

///|
/// [from_syntax_one flag]
fn vctl_from_syntax_one(flag : ControlFlag) -> ControlEntry[Unit] {
  match flag.v {
    ControlTime => EControlTime(duration=system_empty_duration)
    ControlInstructions => EControlInstructions(instructions=Ok(0L))
    ControlProfile(to_file) =>
      EControlProfile(to_file~, profstate=vctl_empty_profstate())
    ControlRedirect(s) => EControlRedirect(fname=s, truncate=true)
    ControlTimeout(timeout) =>
      // don't check_timeout here as the error won't be caught by
      // surrounding Fail
      EControlTimeout(remaining=timeout.to_double())
    ControlAllocLimit(limit) =>
      EControlAllocLimit(remaining=limit, allocated=0L)
    ControlFail => EControlFail(st=())
    ControlSucceed => EControlSucceed(st=())
  }
}

///|
/// [VernacControl.from_syntax]: translate from syntax and add default
/// timeout.
pub fn from_syntax(control : @list.List[ControlFlag]) -> ControlEntries[Unit] {
  vctl_add_default_timeout(control).map(vctl_from_syntax_one)
}
