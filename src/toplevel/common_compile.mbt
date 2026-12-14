// Port of toplevel/common_compile.ml.
//
// Deviations:
// - [flush_all ()] flushes the standard formatters ([toplevel_flush_all]);
//   [exit] is [@boot.exit] (runs the [at_exit] functions).

///|
/// [flush_all ()]
pub fn toplevel_flush_all() -> Unit {
  @vernac.std_ft.val.flush()
  @vernac.err_ft.val.flush()
}

///|
/// [Common_compile.fatal_error msg]
pub fn[T] fatal_error(msg : @lib.Pp) -> T {
  @vernac.std_logger(Error, msg)
  toplevel_flush_all()
  @boot.exit(1)
}

///|
/// [warn_file_no_extension]
let cc_warn_file_no_extension : @lib.WarnMsg[(String, String)] = @lib.CWarnings::create(
  name="file-no-extension",
  category=@lib.CoreCategories::filesystem(),
  x => {
    let (f, ext) = x
    @lib.str("File \"") +
    @lib.str(f) +
    @lib.strbrk("\" has been implicitly expanded to \"") +
    @lib.str(f) +
    @lib.str(ext) +
    @lib.str("\"")
  },
)

///|
/// [ensure_ext ext f]
fn cc_ensure_ext(ext : String, f : String) -> String raise {
  if @boot.Filename::check_suffix(f, ext) {
    f
  } else {
    cc_warn_file_no_extension.warn((f, ext))
    f + ext
  }
}

///|
/// [safe_chop_extension f]
fn cc_safe_chop_extension(f : String) -> String {
  @boot.Filename::chop_extension(f) catch {
    @clib.InvalidArgument(_) => f
  }
}

///|
/// [ensure_bname src tgt]
fn cc_ensure_bname(src : String, tgt : String) -> Unit {
  // OCaml evaluates the components of the pairs right to left
  let tgt = @boot.Filename::basename(tgt)
  let src = @boot.Filename::basename(src)
  let tgt = cc_safe_chop_extension(tgt)
  let src = cc_safe_chop_extension(src)
  if src != tgt {
    fatal_error(
      @lib.str(
        "Source and target file names must coincide, directories can differ",
      ) +
      @lib.fnl() +
      @lib.str("Source: ") +
      @lib.str(src) +
      @lib.fnl() +
      @lib.str("Target: ") +
      @lib.str(tgt),
    )
  }
}

///|
/// [ensure ~ext ~src ~tgt]
fn cc_ensure(ext~ : String, src~ : String, tgt~ : String) -> String raise {
  cc_ensure_bname(src, tgt)
  cc_ensure_ext(ext, tgt)
}

///|
/// [ensure_exists f]
fn cc_ensure_exists(f : String) -> Unit {
  if !(@vernac.get_file_system().file_exists)(f) {
    fatal_error(
      @lib.hov(0, @lib.str("Can't find file") + @lib.spc() + @lib.str(f)),
    )
  }
}

///|
/// [Common_compile.ensure_exists_with_prefix ~src ~tgt ~src_ext ~tgt_ext]
pub fn ensure_exists_with_prefix(
  src~ : String,
  tgt~ : String?,
  src_ext~ : String,
  tgt_ext~ : String,
) -> (String, String) raise {
  let long_f_dot_src = cc_ensure(ext=src_ext, src~, tgt=src)
  cc_ensure_exists(long_f_dot_src)
  let long_f_dot_tgt = match tgt {
    None => cc_safe_chop_extension(long_f_dot_src) + tgt_ext
    Some(f) => cc_ensure(ext=tgt_ext, src=long_f_dot_src, tgt=f)
  }
  (long_f_dot_src, long_f_dot_tgt)
}

///|
/// [Common_compile.ensure_no_pending_proofs ~filename s]
pub fn ensure_no_pending_proofs(
  filename~ : String,
  s : @vernac.Vernacstate,
) -> Unit raise {
  match s.interp.lemmas {
    Some(lemmas) => {
      let pfs = lemmas.get_all_proof_names()
      fatal_error(
        @lib.str("There are pending proofs in file ") +
        @lib.str(filename) +
        @lib.str(": ") +
        @lib.prlist_with_sep(@lib.pr_comma, @lib.str, pfs.rev()) +
        @lib.str("."),
      )
    }
    None => {
      let pm = s.interp.program
      let what_for = @lib.str("file " + filename)
      for pm in pm.to_list() {
        @vernac.Obls::check_solved_obligations(what_for~, pm~)
      }
    }
  }
}
