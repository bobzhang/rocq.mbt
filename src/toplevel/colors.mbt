// Port of toplevel/colors.ml.
//
// Deviations:
// - The polymorphic variant [color] is [Color] ([ON | AUTO | EMACS |
//   OFF] are [ColorOn], [ColorAuto], [ColorEmacs], [ColorOff]).
// - [Terminal.has_style Unix.stdout && Terminal.has_style Unix.stderr] is
//   [@vernac.Terminal::has_style()] (a hook, installed by
//   [install_os_hooks] with [isatty] on both descriptors).

///|
/// [Colors.color]
#derive(Eq, Debug)
pub(all) enum Color {
  ColorOn
  ColorAuto
  ColorEmacs
  ColorOff
}

///|
/// [Colors.init_color opts]
pub fn init_color(opts : Color) -> Unit raise {
  let has_color = match opts {
    ColorOff => false
    ColorEmacs => false
    ColorOn => true
    ColorAuto =>
      @vernac.Terminal::has_style() &&
      @vernac.Terminal::has_style() &&
      (
        // emacs compilation buffer does not support colors by default, its
        // TERM variable is set to "dumb".
        match @env.get_env_var("TERM") {
          Some(t) => t != "dumb"
          None => false
        }
      )
  }
  let term_color = if has_color {
    match @sysinit.Envars::getenv_rocq("_COLORS") {
      None => {
        @vernac.default_styles()
        true
      } // Default colors
      Some("") => false // No color output
      Some(s) => {
        @vernac.parse_color_config(s)
        true
      } // Overwrite all colors
    }
  } else {
    @vernac.default_styles()
    false // textual markers, no color
  }
  if opts == ColorEmacs {
    @vernac.set_emacs_print_strings()
  } else if !term_color {
    @vernac.write_color_enabled(term_color)
    if @vernac.show_diffs() {
      eprintln("Error: -diffs requires enabling -color")
      @boot.exit(1)
    }
  }
  @vernac.init_terminal_output(color=term_color)
}

///|
/// [Colors.print_style_tags opts]
pub fn print_style_tags(opts : Color) -> Unit raise {
  init_color(opts)
  let tags = @vernac.dump_tags()
  let iter = (ts : (String, @vernac.TerminalStyle)) => {
    let (t, st) = ts
    let opt = @vernac.Terminal::eval(st) + t + @vernac.terminal_reset + "\n"
    println(opt.unsafe_substring(start=0, end=opt.length() - 1))
  }
  let make = (ts : (String, @vernac.TerminalStyle)) => {
    let (t, st) = ts
    let tags = @vernac.Terminal::repr(st).map(x => x.to_string())
    t + "=" + tags.join(";")
  }
  let repr = tags.map(make)
  println("ROCQ_COLORS=\"" + repr.to_array().join(":") + "\"")
  tags.each(iter)
  toplevel_flush_all()
}

///|
/// [set_color]
fn colors_set_color(s : String) -> Color {
  match s {
    "yes" | "on" => ColorOn
    "no" | "off" => ColorOff
    "auto" => ColorAuto
    _ => @sysinit.error_wrong_arg("Error: on/off/auto expected after option color")
  }
}

///|
/// [parse_extra color_mode l]
fn colors_parse_extra(
  color_mode : Color,
  l : @list.List[String],
) -> (Color, @list.List[String]) {
  match l {
    More("-color", tail=More(next, tail=rest)) =>
      colors_parse_extra(colors_set_color(next), rest)
    More(x, tail=rest) => {
      let (color_mode, rest) = colors_parse_extra(color_mode, rest)
      (color_mode, rest.prepend(x))
    }
    Empty => (color_mode, @list.List([]))
  }
}

///|
/// [Colors.parse_extra_colors ~emacs extras]
pub fn parse_extra_colors(
  emacs~ : Bool,
  extras : @list.List[String],
) -> (Color, @list.List[String]) {
  let (c, extras) = colors_parse_extra(ColorAuto, extras)
  // we parse -color but ignore it when -emacs maybe should be the other way
  // (ignore -emacs for color printing if -color is given)?
  let c = if emacs { ColorEmacs } else { c }
  (c, extras)
}
