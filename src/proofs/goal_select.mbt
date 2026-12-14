// Port of proofs/goal_select.ml: goal selectors ("!", "all", "n", lists
// of ranges) and the "Default Goal Selector" option.
//
// Deviations:
// - [Goal_select.t] is [GoalSelect]; [tclSELECT] is [tcl_select].
// - [int_of_string] is [@string.parse_int] (which also accepts the
//   [0x]/[0o]/[0b] prefixes and [_] separators of OCaml).
// - The option is declared at initialisation (top-level [let]).

///|
/// Goal_select.t
pub(all) enum GoalSelect {
  SelectAlreadyFocused
  SelectList(@list.List[@engine.GoalRangeSelector])
  SelectAll
}

///|
/// Goal_select.select_nth
pub fn select_nth(n : Int) -> GoalSelect {
  SelectList(@list.List::singleton(NthSelector(n)))
}

///|
fn pr_id_selector(id : @library.Qualid) -> @lib.Pp {
  @lib.str("[") + @library.pr_qualid(id) + @lib.str("]")
}

///|
fn pr_range_selector(s : @engine.GoalRangeSelector) -> @lib.Pp {
  match s {
    NthSelector(i) => @lib.int(i)
    RangeSelector((i, j)) => @lib.int(i) + @lib.str("-") + @lib.int(j)
    IdSelector(id) => pr_id_selector(id)
  }
}

///|
/// Goal_select.pr_goal_selector
pub fn pr_goal_selector(g : GoalSelect) -> @lib.Pp {
  match g {
    SelectAlreadyFocused => @lib.str("!")
    SelectAll => @lib.str("all")
    SelectList(l) => @lib.prlist_with_sep(@lib.pr_comma, pr_range_selector, l)
  }
}

///|
/// Goal_select.parse_goal_selector (not exported in the .mli; public here
/// for the tests and the toplevel).
pub fn parse_goal_selector(s : String) -> GoalSelect raise @lib.UserError {
  match s {
    "!" => SelectAlreadyFocused
    "all" => SelectAll
    i => {
      let err_msg = "The default selector must be \"all\", \"!\" or a natural number."
      let i = @string.parse_int(i) catch {
        _ => @lib.user_err(@lib.str(err_msg))
      }
      if i < 0 {
        @lib.user_err(@lib.str(err_msg))
      }
      select_nth(i)
    }
  }
}

///|
/// Default goal selector: selector chosen when a tactic is applied without
/// an explicit selector.
let default_goal_selector : @library.Getter[GoalSelect] = @library.declare_interpreted_string_option_and_ref(
  s => parse_goal_selector(s),
  v => @lib.string_of_ppcmds(pr_goal_selector(v)),
  key=["Default", "Goal", "Selector"],
  value=select_nth(1),
) catch {
  e =>
    abort(
      "Goal_select: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
/// Goal_select.get_default_goal_selector
pub fn get_default_goal_selector() -> GoalSelect {
  (default_goal_selector.get)()
}

///|
/// Goal_select.tclSELECT: select a subset of the goals.
pub fn[A] tcl_select(
  nosuchgoal? : @engine.Tactic[A],
  g : GoalSelect,
  tac : @engine.Tactic[A],
) -> @engine.Tactic[A] {
  match g {
    SelectList(More(NthSelector(i), tail=Empty)) =>
      @engine.tcl_focus(nosuchgoal?, i, i, tac)
    SelectList(More(IdSelector(id), tail=Empty)) =>
      @engine.tcl_focusid(nosuchgoal?, id, tac)
    SelectList(l) => @engine.tcl_focusselectorlist(nosuchgoal?, l, tac)
    SelectAll => tac
    SelectAlreadyFocused =>
      @engine.tcl_bind(@engine.numgoals(), n => if n == 1 {
        tac
      } else {
        let e = @lib.UserError(
          None,
          @lib.str("Expected a single focused goal but ") +
          @lib.int(n) +
          @lib.str(" goals are focused."),
        )
        @engine.tcl_zero(e)
      })
  }
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(default_goal_selector)
}
