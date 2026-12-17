// Port of certificate.ml of the rocq-micromega-plugin package
// (src/certificate.ml): it differs from Rocq's
// plugins/micromega/certificate.ml (src/plugins/micromega/certificate.mbt)
// only by the key of the option "Dump Arith", here "Micromega Dump Arith".
//
// Deviations:
// - The module is not copied: its functions are those of
//   src/plugins/micromega/certificate.mbt ([@micromega.Certificate]); only
//   the option of the module is the plugin's own (a distinct option, as
//   upstream), and [lia] and [nlia], which read it in [gen_bench], are
//   [certificate_lia] / [certificate_nlia], calling
//   [@micromega.Certificate::lia] / [nlia] with the getter of this option.
//   They run with the plugin's own [Simplex.profile_info] ([with_simplex],
//   simplex.mbt), which only [lia] and [nlia] update (through
//   [Simplex.integer_solver]). The other module-level state of
//   certificate.ml (the counter naming the dumped files) is shared with the
//   built-in plugin.
// - The option is the registering top-level [certificate_dump_file] (kept
//   alive by init_order.mbt).

///|
/// [let { Goptions.get = dump_file } = Goptions.declare_stringopt_option_and_ref
///  ~key:["Micromega"; "Dump"; "Arith"] ~value:None ()]: if set to some
/// [file], arithmetic goals are dumped in [file].v
let certificate_dump_file : @library.Getter[String?] = @library.declare_stringopt_option_and_ref(
  key=["Micromega", "Dump", "Arith"],
  value=None,
) catch {
  e => abort("Certificate: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

///|
/// [Certificate.lia depth sys]
fn certificate_lia(
  prfdepth : Int32,
  sys : @list.List[
    (@micromega_core.PExpr[@micromega_core.Z], @micromega_core.Op1),
  ],
) -> ZRes raise {
  with_simplex(() => {
    Certificate::lia_dumped_to(certificate_dump_file, prfdepth, sys)
  })
}

///|
/// [Certificate.nlia depth sys]
fn certificate_nlia(
  prfdepth : Int32,
  sys : @list.List[
    (@micromega_core.PExpr[@micromega_core.Z], @micromega_core.Op1),
  ],
) -> ZRes raise {
  with_simplex(() => {
    Certificate::nlia_dumped_to(certificate_dump_file, prfdepth, sys)
  })
}
