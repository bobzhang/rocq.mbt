// Port of toplevel/coqrc.ml (loading of the resource file) and
// toplevel/load.ml (interactive load file simulation).
//
// Deviations:
// - [CUnix.file_readable_p] is "the file exists" (no access rights check).

///|
/// [rcdefaultname]
let coqrc_rcdefaultname : String = "coqrc"

///|
/// [CUnix.file_readable_p]
fn coqrc_file_readable_p(f : String) -> Bool {
  os_real_file_exists(f)
}

///|
/// [Coqrc.load_rcfile ~rcfile ~state]: loading of the resource file.
/// rcfile is either $XDG_CONFIG_HOME/.coqrc.VERSION, or
/// $XDG_CONFIG_HOME/.coqrc if the first one does not exist.
pub fn load_rcfile(
  rcfile~ : String?,
  state~ : VernacState,
) -> VernacState raise {
  try {
    match rcfile {
      Some(rcfile) =>
        if coqrc_file_readable_p(rcfile) {
          load_vernac(check=true, state~, rcfile)
        } else {
          raise @vernac.SysError("Cannot read rcfile: " + rcfile)
        }
      None => {
        let warn = (x : String) => @lib.Feedback::msg_warning(@lib.str(x))
        let version = @boot.coq_config.version
        // OCaml evaluates the elements of the list right to left
        let e4 = @boot.Filename::concat(
          @sysinit.Envars::home(warn~),
          "." + coqrc_rcdefaultname,
        )
        let e3 = @boot.Filename::concat(
          @sysinit.Envars::home(warn~),
          "." + coqrc_rcdefaultname + "." + version,
        )
        let e2 = @boot.Filename::concat(
          @sysinit.Envars::xdg_config_home(warn),
          coqrc_rcdefaultname,
        )
        let e1 = @boot.Filename::concat(
          @sysinit.Envars::xdg_config_home(warn),
          coqrc_rcdefaultname + "." + version,
        )
        let candidates = [e1, e2, e3, e4]
        match candidates.search_by(coqrc_file_readable_p) {
          None => state
          Some(i) => load_vernac(check=true, state~, candidates[i])
        }
      }
    }
  } catch {
    reraise => {
      @lib.Feedback::msg_info(@lib.str("Load of rcfile failed."))
      raise reraise
    }
  }
}

///|
/// [Load.load_init_file opts ~state]
fn load_init_file(
  opts : @sysinit.Coqargs,
  state~ : VernacState,
) -> VernacState raise {
  if opts.pre.load_rcfile {
    @vernac.in_phase(
      phase=LoadingRcFile,
      _ => load_rcfile(rcfile=opts.config.rcfile, state~),
      (),
    )
  } else {
    @lib.Flags::if_verbose(
      x => @lib.Feedback::msg_info(x),
      @lib.str("Skipping rcfile loading."),
    )
    state
  }
}

///|
/// [Load.load_vernacular opts ~state]
fn load_vernacular(
  opts : @sysinit.Coqargs,
  state~ : VernacState,
) -> VernacState raise {
  let mut state = state
  for f_in in opts.pre.load_vernacular_list {
    let s = @vernac.locate_file(f_in)
    state = load_vernac(check=true, state~, s)
  }
  state
}

///|
/// [Load.load_init_vernaculars opts ~state]
pub fn load_init_vernaculars(
  opts : @sysinit.Coqargs,
  state~ : VernacState,
) -> VernacState raise {
  let state = load_init_file(opts, state~)
  let state = load_vernacular(opts, state~)
  state
}
