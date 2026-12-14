// Port of vernac/vernacoptions.ml: the Set/Unset/Add/Remove/Test/Print
// option commands.
//
// Deviations:
// - [Deprecation.Version.v9_1] is [@lib.Deprecation::get_generic_cat("9.1")].
// - [vernac_mem_option] etc. take the table values as an [Array] (the
//   [Goptions.iter_table] of src/library); the [Not_found] of
//   [get_table]/[print_option_value] is [@library.NotFound].

///|
fn vopt_set_option_base(
  locality~ : @library.OptionLocality,
  stage~ : @library.Stage,
  key : Array[String],
  opt : OptionSetting,
) -> Unit raise {
  match opt {
    OptionUnset => @library.unset_option_value_gen(locality~, stage~, key)
    OptionSetString(s) =>
      @library.set_string_option_value_gen(locality~, stage~, key, s)
    OptionSetInt(n) =>
      @library.set_int_option_value_gen(locality~, stage~, key, Some(n))
    OptionSetTrue =>
      @library.set_bool_option_value_gen(locality~, stage~, key, true)
  }
}

///|
let vopt_warn_set_append_deprecated : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="set-append-deprecated",
  category=@lib.Deprecation::get_generic_cat("9.1"),
  _ => @lib.str("Set ... Append is not supported."),
)

///|
/// [Vernacoptions.vernac_set_option ~locality ~stage table v]
pub fn vernac_set_option(
  locality~ : @library.OptionLocality,
  stage~ : @library.Stage,
  table : Array[String],
  v : OptionSetting,
) -> Unit raise {
  if table.length() == 0 {
    raise Failure("List.last")
  }
  let table = if table[table.length() - 1] == "Append" {
    let table = table[:table.length() - 1].to_array()
    match table {
      ["Warnings"] | ["Debug"] => ()
      _ =>
        @lib.user_err(
          @lib.str("Set ... Append not allowed with ") +
          @lib.prlist_with_sep(@lib.spc, @lib.str, @list.List(table)) +
          @lib.str("."),
        )
    }
    vopt_warn_set_append_deprecated.warn(())
    table
  } else {
    table
  }
  vopt_set_option_base(locality~, stage~, table, v)
}

///|
fn vopt_iter_table(
  f : (@library.TableOfA[@library.TableValue], @kernel.Env, @library.TableValue) -> Unit raise,
  k : Array[String],
  v : Array[@library.TableValue],
) -> Unit raise {
  @library.iter_table(@library.Global::env(), f, k, v)
}

///|
/// [Vernacoptions.vernac_add_option]
pub fn vernac_add_option(
  local_ : @library.Locality,
  k : Array[String],
  v : Array[@library.TableValue],
) -> Unit raise {
  vopt_iter_table((table, env, x) => (table.add)(env, local_, x), k, v)
}

///|
/// [Vernacoptions.vernac_remove_option]
pub fn vernac_remove_option(
  local_ : @library.Locality,
  k : Array[String],
  v : Array[@library.TableValue],
) -> Unit raise {
  vopt_iter_table((table, env, x) => (table.remove)(env, local_, x), k, v)
}

///|
/// [Vernacoptions.vernac_mem_option]
pub fn vernac_mem_option(
  k : Array[String],
  v : Array[@library.TableValue],
) -> Unit raise {
  vopt_iter_table((table, env, x) => (table.mem)(env, x), k, v)
}

///|
/// [Vernacoptions.vernac_print_option]
pub fn vernac_print_option(key : Array[String]) -> Unit raise {
  let table = @library.get_table(key) catch {
    @library.NotFound => {
      @library.print_option_value(key) catch {
        @library.NotFound => @library.error_undeclared_key(key)
        e => raise e
      }
      return
    }
    e => raise e
  }
  (table.print)()
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(vopt_warn_set_append_deprecated)
}
