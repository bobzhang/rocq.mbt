// Port of proofs/proof_bullet.ml: bullets ("-", "*", "+") and the
// "Bullet Behavior" option.
//
// Deviations:
// - [Proof_bullet.t] is [Bullet]; [register_behavior], [put], [suggest]
//   are [Bullet::register_behavior], [Bullet::put], [Bullet::suggest]; the
//   record [behavior] is [BulletBehavior] (its [put]/[suggest] closures may
//   raise).
// - The [Strict] module: [Strict.suggestion] is [StrictSuggestion],
//   [Strict.FailedBullet] is the suberror [FailedBullet], [Strict.strict]
//   is [strict_behavior].
// - The behaviours table is a [Map] (the OCaml [Hashtbl.add] shadows an
//   earlier binding of the same name, [Hashtbl.find] returns the latest:
//   the same as replacing it).
// - An error raised by [suggest] inside the [SuggestNoSuchGoals] printer
//   is rendered as "<in exception printer>: ..." (OCaml's [print_gen]
//   catches exceptions of printers; the MoonBit handlers cannot raise).
// - The behaviours "None" and "Strict Subproofs", the option and the error
//   printers are registered at initialisation ([fn init] and top-level
//   [let]s).

///|
/// Proof_bullet.t
pub(all) enum Bullet {
  Dash(Int32)
  Star(Int32)
  Plus(Int32)
}

///|
fn bullet_eq(b1 : Bullet, b2 : Bullet) -> Bool {
  match (b1, b2) {
    (Dash(n1), Dash(n2)) => n1 == n2
    (Star(n1), Star(n2)) => n1 == n2
    (Plus(n1), Plus(n2)) => n1 == n2
    _ => false
  }
}

///|
fn pr_bullet(b : Bullet) -> @lib.Pp {
  match b {
    Dash(n) => @lib.str("".pad_end(n, '-'))
    Star(n) => @lib.str("".pad_end(n, '*'))
    Plus(n) => @lib.str("".pad_end(n, '+'))
  }
}

///|
/// Proof_bullet.behavior: a [put] function which is called when a bullet
/// prefixes a tactic, a [suggest] function suggesting the right bullet to
/// use on a given proof, together with a name to identify the behavior.
pub(all) struct BulletBehavior {
  name : String
  put : (Proof, Bullet) -> Proof raise
  suggest : (Proof) -> @lib.Pp raise
}

///|
let behaviors : Map[String, BulletBehavior] = Map([])

///|
/// Proof_bullet.register_behavior: a registered behavior can then be
/// accessed through the command [Set Bullet Behavior "name"].
pub fn Bullet::register_behavior(b : BulletBehavior) -> Unit {
  behaviors[b.name] = b
}

// initial modes

///|
let none_behavior : BulletBehavior = {
  name: "None",
  put: (x, _) => x,
  suggest: _ => @lib.mt(),
}

///|
/// Proof_bullet.Strict.suggestion
pub(all) enum StrictSuggestion {
  /// this bullet is mandatory here
  Suggest(Bullet)
  /// no mandatory bullet here, but this bullet is unfinished
  Unfinished(Bullet)
  /// No mandatory bullet (or brace) here, no bullet pending, some focused
  /// goals exists.
  NoBulletInUse
  /// Some unfocussed goal exists "{" needed to focus them
  NeedClosingBrace
  /// No more goal anywhere
  ProofFinished
}

///|
/// give a message only if more informative than the standard rocq message
fn suggest_on_solved_goal(sugg : StrictSuggestion) -> @lib.Pp {
  match sugg {
    NeedClosingBrace => @lib.str("Try unfocusing with \"}\".")
    NoBulletInUse => @lib.mt()
    ProofFinished => @lib.mt()
    Suggest(b) =>
      @lib.str("Focus next goal with bullet ") + pr_bullet(b) + @lib.str(".")
    Unfinished(b) =>
      @lib.str("The current bullet ") +
      pr_bullet(b) +
      @lib.str(" is unfinished.")
  }
}

///|
/// give always a message.
fn suggest_on_error(sugg : StrictSuggestion) -> @lib.Pp {
  match sugg {
    NeedClosingBrace => @lib.str("Try unfocusing with \"}\".")
    // This should never raise an error.
    NoBulletInUse => abort("Proof_bullet.suggest_on_error: NoBulletInUse")
    ProofFinished => @lib.str("No more goals.")
    Suggest(b) => @lib.str("Expecting ") + pr_bullet(b) + @lib.str(".")
    Unfinished(b) =>
      @lib.str("Current bullet ") + pr_bullet(b) + @lib.str(" is not finished.")
  }
}

///|
/// Proof_bullet.Strict.FailedBullet
pub(all) suberror FailedBullet {
  FailedBullet(Bullet, StrictSuggestion)
}

///|
/// spiwack: we need only one focus kind as we keep a stack of (distinct!)
/// bullets
let bullet_kind : FocusKind[@list.List[Bullet]] = new_focus_kind("bullet_kind")

///|
let bullet_cond : FocusCondition[@list.List[Bullet]] = done_cond(
  loose_end=true,
  bullet_kind,
)

///|
/// spiwack: as it is bullets are reset (locally) by *any* non-bullet
/// focusing command
fn get_bullets(pr : Proof) -> @list.List[Bullet] {
  if Proof::is_last_focus(bullet_kind, pr) {
    Proof::get_at_focus(bullet_kind, pr) catch {
      NoSuchFocus => abort("Proof_bullet.get_bullets: NoSuchFocus")
    }
  } else {
    @list.List([])
  }
}

///|
fn has_bullet(bul : Bullet, pr : Proof) -> Bool {
  get_bullets(pr).iter().any(b => bullet_eq(bul, b))
}

///|
/// pop a bullet from proof [pr]. There should be at least one bullet in
/// use. If pop impossible (pending proofs on this level of bullet or
/// higher) then raise [Proof.CannotUnfocusThisWay].
fn bullet_pop(pr : Proof) -> (Proof, Bullet)? raise {
  match get_bullets(pr) {
    More(b, ..) => Some((Proof::unfocus(bullet_kind, pr), b))
    _ => None
  }
}

///|
fn bullet_push(b : Bullet, pr : Proof) -> Proof raise NoSuchGoals {
  Proof::focus(bullet_cond, get_bullets(pr).prepend(b), 1, pr)
}

///|
fn suggest_bullet(prf : Proof) -> StrictSuggestion raise {
  if prf.is_done() {
    ProofFinished
  } else if !prf.no_focused_goal() {
    // No suggestion if a bullet is not mandatory, look for an unfinished
    // bullet
    match get_bullets(prf) {
      More(b, ..) => Unfinished(b)
      _ => NoBulletInUse
    }
  } else {
    // There is no goal under focus but some are unfocussed, let us look at
    // the bullet needed.
    let mut prf = prf
    while true {
      match bullet_pop(prf) {
        Some((prf2, b)) => {
          // pop went well, this means that there are no more goals *under
          // this* bullet b, see if a new b can be pushed.
          let ok = try {
            ignore(bullet_push(b, prf2))
            true
          } catch {
            e => if @lib.CErrors::noncritical(e) { false } else { raise e }
          }
          if ok {
            return Suggest(b)
          }
          // b could not be pushed, so we must look for a outer bullet
          prf = prf2
        }
        // No pop was possible, but there are still subgoals somewhere:
        // there must be a "}" to use.
        None => return NeedClosingBrace
      }
    }
    abort("unreachable")
  }
}

///|
fn pop_until(prf : Proof, bul : Bullet) -> Proof raise {
  let mut prf = prf
  while true {
    let (prf2, b) = match bullet_pop(prf) {
      Some(x) => x
      None => abort("Proof_bullet.pop_until: Option.get")
    }
    if bullet_eq(bul, b) {
      return prf2
    }
    prf = prf2
  }
  abort("unreachable")
}

///|
fn strict_put(p : Proof, bul : Bullet) -> Proof raise {
  try {
    if !has_bullet(bul, p) {
      // bullet is not in use, so pushing it is always ok unless no goal
      // under focus.
      bullet_push(bul, p)
    } else {
      match suggest_bullet(p) {
        // suggested_bullet is mandatory and you gave the right one
        Suggest(suggested_bullet) if bullet_eq(bul, suggested_bullet) => {
          let p2 = pop_until(p, bul)
          bullet_push(bul, p2)
        }
        // the bullet you gave is in use but not the right one
        sugg => raise FailedBullet(bul, sugg)
      }
    }
  } catch {
    // push went bad
    NoSuchGoals(_) => raise FailedBullet(bul, suggest_bullet(p))
    e => raise e
  }
}

///|
/// Proof_bullet.Strict.strict: "Strict Subproofs".
/// - If this bullet follows another one of its kind, defocuses then focuses
///   (which fails if the focused subproof is not complete).
/// - If it is the first bullet of its kind, then focuses a new subproof.
pub let strict_behavior : BulletBehavior = {
  name: "Strict Subproofs",
  put: strict_put,
  suggest: prf => suggest_on_solved_goal(suggest_bullet(prf)),
}

///|
fn init_proof_bullet_1() -> Unit {
  Bullet::register_behavior(none_behavior)
  @lib.CErrors::register_handler(e => {
    match e {
      FailedBullet(b, sugg) => {
        let prefix = @lib.str("Wrong bullet ") + pr_bullet(b) + @lib.str(": ")
        Some(@lib.str("[Focus]") + @lib.spc() + prefix + suggest_on_error(sugg))
      }
      _ => None
    }
  })
  Bullet::register_behavior(strict_behavior)
}

///|
/// Current bullet behavior, controlled by the option
let current_behavior_getter : @library.Getter[BulletBehavior] = {
  // the behaviours must be registered before the option is declared
  Bullet::register_behavior(none_behavior)
  Bullet::register_behavior(strict_behavior)
  @library.declare_interpreted_string_option_and_ref(
    key=["Bullet", "Behavior"],
    value=strict_behavior,
    n => {
      match behaviors.get(n) {
        Some(b) => b
        None =>
          @lib.user_err(@lib.str("Unknown bullet behavior: \"" + n + "\"."))
      }
    },
    v => v.name,
  ) catch {
    e =>
      abort(
        "Proof_bullet: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
fn current_behavior() -> BulletBehavior {
  (current_behavior_getter.get)()
}

///|
/// Proof_bullet.put: handles focusing/defocusing with bullets.
pub fn Bullet::put(p : Proof, b : Bullet) -> Proof raise {
  (current_behavior().put)(p, b)
}

///|
/// Proof_bullet.suggest
pub fn Bullet::suggest(p : Proof) -> @lib.Pp raise {
  (current_behavior().suggest)(p)
}

///|
fn init_proof_bullet_2() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      SuggestNoSuchGoals(n, proof) => {
        // An error raised by the printer is reported as in
        // [CErrors.print_gen] ("exception in error printer").
        let suffix = Bullet::suggest(proof) catch {
          e2 =>
            return Some(
              @lib.str("<in exception printer>:") +
              @lib.spc() +
              @lib.CErrors::print(e2),
            )
        }
        Some(
          @lib.str("No such ") +
          @lib.str(@clib.CString::plural(n, "goal")) +
          @lib.str(".") +
          @lib.pr_non_empty_arg(x => x, suffix),
        )
      }
      _ => None
    }
  })
}
