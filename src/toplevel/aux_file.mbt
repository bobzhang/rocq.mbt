// Port of lib/aux_file.ml (the writing side): the ".foo.aux" file of a
// compilation. It lives here because src/lib has no file I/O; the lower
// layers record through the hooks [@vernac.set_aux_file_recorder]
// (Declare's "context_used") and [@vernac.ProofUsing::set_aux_recorder]
// ("suggest_proof_using"), installed by [start_aux_file] and removed by
// [stop_aux_file].
//
// The file format is a header ("COQAUX%d %s %s\n" version hex_hash path)
// followed by an arbitrary number of entries ("%d %d %s %S\n" loc_begin
// loc_end key value).
//
// Deviations:
// - Not ported: the reading side ([load_aux_file_for], [get], [set],
//   [contents], [empty_aux_file]) which only serves the asynchronous proof
//   scheduler's compilation hints (see src/stm).
// - [%S] is OCaml's [String.escaped] between double quotes
//   ([aux_escaped]).
// - [aux_suspend] / [aux_resume] (not upstream) suspend the file of the
//   current compilation during the in-process compilation of a dependency
//   (ccompile.mbt), which upstream runs in another process.

///|
let aux_version : Int32 = 1

///|
let aux_oc : Ref[@vernac.OutChannel?] = Ref(None)

///|
/// [Aux_file.aux_file_name_for vfile]
pub fn aux_file_name_for(vfile : String) -> String raise {
  let fn_ = "." +
    @boot.Filename::chop_extension(@boot.Filename::basename(vfile)) +
    ".aux"
  @boot.Filename::concat(@boot.Filename::dirname(vfile), fn_)
}

///|
/// [CUnix.remove_path_dot]
fn aux_remove_path_dot(p : String) -> String {
  let curdir = "./"
  let n = curdir.length()
  let l = p.length()
  if p.has_prefix(curdir) {
    if l == n {
      // [Filename.current_dir_name]
      "."
    } else {
      // [cut_after_dirsep p curdir_len]
      let mut i = n
      while i <= l - 1 && p[i] == '/' {
        i += 1
      }
      aux_remove_path_dot(p.unsafe_substring(start=i, end=l))
    }
  } else {
    p
  }
}

///|
/// [mk_absolute vfile]
fn aux_mk_absolute(vfile : String) -> String {
  let vfile = aux_remove_path_dot(vfile)
  if @boot.Filename::is_relative(vfile) {
    // [CUnix.correct_path vfile (Sys.getcwd ())]
    @boot.Filename::concat((@vernac.get_file_system().getcwd)(), vfile)
  } else {
    vfile
  }
}

///|
/// OCaml's [String.escaped] (the [%S] conversion without the quotes).
fn aux_escaped(s : String) -> String {
  let sb = StringBuilder()
  for b in @utf8.encode(s) {
    let c = b.to_int()
    match c {
      0x22 => sb.write_string("\\\"")
      0x5c => sb.write_string("\\\\")
      0x0a => sb.write_string("\\n")
      0x09 => sb.write_string("\\t")
      0x0d => sb.write_string("\\r")
      0x08 => sb.write_string("\\b")
      _ =>
        if c >= 0x20 && c <= 0x7e {
          sb.write_char(c.unsafe_to_char())
        } else {
          let d = c.to_string()
          sb.write_string(
            "\\" + "000".unsafe_substring(start=0, end=3 - d.length()) + d,
          )
        }
    }
  }
  sb.to_string()
}

///|
/// [Aux_file.start_aux_file ~aux_file ~v_file]
pub fn start_aux_file(aux_file~ : String, v_file~ : String) -> Unit {
  let vfile = aux_mk_absolute(v_file)
  try {
    let oc = os_open_out(aux_file)
    aux_oc.val = Some(oc)
    (oc.output_string)(
      "COQAUX\{aux_version} " + os_digest_file(vfile) + " " + vfile + "\n",
    )
  } catch {
    SysError(_) => ()
  }
  aux_install_recorders(true)
}

///|
/// Whether the recorders of the lower layers are installed (between
/// [start_aux_file] and [stop_aux_file]).
let aux_recorders_installed : Ref[Bool] = Ref(false)

///|
/// Install (or remove) the recorders of the lower layers (see the header).
fn aux_install_recorders(on : Bool) -> Unit {
  aux_recorders_installed.val = on
  if on {
    @vernac.set_aux_file_recorder(Some((k, v) => record_in_aux(k, v)))
    @vernac.ProofUsing::set_aux_recorder(
      Some(v => record_in_aux("suggest_proof_using", v)),
    )
  } else {
    @vernac.set_aux_file_recorder(None)
    @vernac.ProofUsing::set_aux_recorder(None)
  }
}

///|
/// The state of the auxiliary file: channel, current location, recorders.
priv struct AuxState {
  oc : @vernac.OutChannel?
  loc : @lib.Loc?
  recorders : Bool
}

///|
/// Suspend the auxiliary file of the current compilation, without closing
/// it, for the in-process compilation of a dependency (not upstream, see
/// ccompile.mbt): nothing is recorded until [aux_resume].
fn aux_suspend() -> AuxState {
  let st = {
    oc: aux_oc.val,
    loc: aux_current_loc.val,
    recorders: aux_recorders_installed.val,
  }
  aux_oc.val = None
  aux_current_loc.val = None
  aux_install_recorders(false)
  st
}

///|
/// Resume the auxiliary file suspended by [aux_suspend].
fn aux_resume(st : AuxState) -> Unit {
  aux_oc.val = st.oc
  aux_current_loc.val = st.loc
  aux_install_recorders(st.recorders)
}

///|
/// [Aux_file.stop_aux_file ()]
pub fn stop_aux_file() -> Unit {
  match aux_oc.val {
    Some(oc) => (oc.close)()
    None => ()
  }
  aux_oc.val = None
  aux_install_recorders(false)
}

///|
/// [Aux_file.recording ()]
pub fn aux_recording() -> Bool {
  aux_oc.val is Some(_)
}

///|
/// [Aux_file.record_in_aux_at ?loc key v]
pub fn record_in_aux_at(loc? : @lib.Loc, key : String, v : String) -> Unit {
  match aux_oc.val {
    Some(oc) =>
      match loc {
        Some(loc) =>
          (oc.output_string)(
            "\{loc.bp} \{loc.ep} " + key + " \"" + aux_escaped(v) + "\"\n",
          )
        None =>
          (oc.output_string)("0 0 " + key + " \"" + aux_escaped(v) + "\"\n")
      }
    None => ()
  }
}

///|
let aux_current_loc : Ref[@lib.Loc?] = Ref(None)

///|
/// [Aux_file.record_in_aux_set_at ?loc ()]
pub fn record_in_aux_set_at(loc? : @lib.Loc) -> Unit {
  aux_current_loc.val = loc
}

///|
/// [Aux_file.record_in_aux key v]
pub fn record_in_aux(key : String, v : String) -> Unit {
  record_in_aux_at(loc?=aux_current_loc.val, key, v)
}
