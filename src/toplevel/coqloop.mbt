// TEMPORARY stub of toplevel/coqloop.ml (to be replaced by the port).

///|
/// [Coqloop.coqloop_feed]
pub fn coqloop_feed(fb : @lib.Feedback) -> Unit {
  match fb.contents {
    Message(Error, _, _, _) => ()
    Message(lvl, loc, qf, msg) =>
      @vernac.std_logger(
        qf~,
        pre_hdr?=loc.map(l => l.pr() + @lib.str(":") + @lib.fnl()),
        lvl,
        msg,
      )
    _ => ()
  }
}

///|
/// [Coqloop.run ~opts ~state]
pub fn coqloop_run(
  opts~ : @sysinit.Coqargs,
  state~ : VernacState,
) -> Unit raise {
  ignore(opts)
  ignore(state)
}
