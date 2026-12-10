// Tests of number_string.mbt and g_number_string.mlg: the plugin is
// activated by [Declare ML Module
// "rocq-runtime.plugins.number_string_notation"], the Number Notation and
// String Notation commands run end-to-end through Vernacinterp on small
// copies of Corelib's Decimal / Hexadecimal / Number / Byte types, and the
// messages are compared with upstream's (test-suite/output/
// NumberNotations.out where the same commands are used, the messages of
// number_string.ml otherwise).

///|
/// The interpretation state of a test.
struct NstrT {
  mut st : @vernac.Vernacstate
}

///|
fn nstr_test_no_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  @lib.user_err(@lib.str("nstr test: no library ") + @lib.str(dp.to_string()))
}

///|
/// The message of an error, with its location.
fn nstr_test_msg(e : Error) -> String {
  let loc = match @lib.Loc::get_loc(e) {
    Some(loc) => "[\{loc.bp}-\{loc.ep}] "
    None => ""
  }
  loc + @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Parse and interpret one sentence; return the messages it printed
/// (except the declaration messages).
fn NstrT::run(self : NstrT, s : String) -> String raise {
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, loc, _, pp) => {
        let s = @lib.string_of_ppcmds(pp)
        if !(s.has_suffix(" is declared") ||
          s.has_suffix(" is defined") ||
          s.contains(" is recursively defined")) {
          let loc = match loc {
            Some(loc) => "[\{loc.bp}-\{loc.ep}] "
            None => ""
          }
          msgs.push(loc + lvl.prefix() + "|" + s)
        }
      }
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(id)
  let cmd = match @parsing.Procq::parse_string(@vernac.main_entry(None), s) {
    Some(cmd) => cmd
    None => fail("\{s}: end of input")
  }
  self.st = @vernac.interp(intern=nstr_test_no_intern, st=self.st, cmd)
  msgs.join("\n")
}

///|
/// Run sentences; return, one per line, the sentences that printed
/// something or failed, with their messages / errors.
fn NstrT::script(self : NstrT, sentences : Array[String]) -> String {
  let out = []
  for s in sentences {
    let r = self.run(s) catch { e => "error: " + nstr_test_msg(e) }
    if r != "" {
      out.push(s + " => " + r)
    }
  }
  out.join("\n")
}

///|
/// The names of the 256 constructors of Corelib's [byte] (Byte.v).
fn nstr_test_byte_names() -> Array[String] {
  let hex = "0123456789abcdef"
  let names = []
  for i in 0..<256 {
    names.push(
      "x" +
      hex[i / 16:i / 16 + 1].to_string() +
      hex[i % 16:i % 16 + 1].to_string(),
    )
  }
  names
}

///|
/// The prelude: copies of the parts of Corelib's Init (Datatypes.v,
/// Decimal.v, Hexadecimal.v, Number.v, Byte.v) used by the notations.
fn nstr_test_prelude() -> Array[String] {
  let decimal_digits = "Nil | D0 (_:uint) | D1 (_:uint) | D2 (_:uint) | D3 (_:uint) | D4 (_:uint) | D5 (_:uint) | D6 (_:uint) | D7 (_:uint) | D8 (_:uint) | D9 (_:uint)"
  [
    "Declare ML Module \"rocq-runtime.plugins.number_string_notation\".",
    "Reserved Notation \"x -> y\" (at level 99, right associativity, y at level 200).",
    "Reserved Notation \"- x\" (at level 35, right associativity).",
    "Notation \"A -> B\" := (forall (_ : A), B).",
    "Inductive nat : Set := O : nat | S : nat -> nat.",
    "Inductive option (A:Type) : Type := Some : A -> option A | None : option A.",
    "Arguments Some {A} a.",
    "Arguments None {A}.",
    "Register option as core.option.type.",
    "Inductive unit : Set := tt : unit.",
    "Inductive Empty_set : Set := .",
    "Inductive bool : Set := true | false.",
    "#[universes(template)] Inductive sum (A B:Type) : Type := inl : A -> sum A B | inr : B -> sum A B.",
    "Inductive list (A : Type) : Type := nil : list A | cons : A -> list A -> list A.",
    "Arguments nil {A}.",
    "Arguments cons {A} a l.",
    "Register list as core.list.type.",
    "Fixpoint add (n m : nat) : nat := match n with O => m | S p => S (add p m) end.",
    "Module Decimal.",
    "Inductive uint := " + decimal_digits + ".",
    "Variant signed_int := Pos (d:uint) | Neg (d:uint).",
    "Notation int := signed_int.",
    "Variant decimal := Decimal (i:int) (f:uint) | DecimalExp (i:int) (f:uint) (e:int).",
    "Register uint as num.uint.type.",
    "Register int as num.int.type.",
    "Register decimal as num.decimal.type.",
    "End Decimal.",
    "Module Hexadecimal.",
    "Inductive uint := " +
    decimal_digits +
    " | Da (_:uint) | Db (_:uint) | Dc (_:uint) | Dd (_:uint) | De (_:uint) | Df (_:uint).",
    "Variant signed_int := Pos (d:uint) | Neg (d:uint).",
    "Notation int := signed_int.",
    "Variant hexadecimal := Hexadecimal (i:int) (f:uint) | HexadecimalExp (i:int) (f:uint) (e:Decimal.int).",
    "Register uint as num.hexadecimal_uint.type.",
    "Register int as num.hexadecimal_int.type.",
    "Register hexadecimal as num.hexadecimal.type.",
    "End Hexadecimal.",
    "Module Number.",
    "Variant uint := UIntDecimal (u:Decimal.uint) | UIntHexadecimal (u:Hexadecimal.uint).",
    "Variant signed_int := IntDecimal (i:Decimal.int) | IntHexadecimal (i:Hexadecimal.int).",
    "Notation int := signed_int.",
    "Variant number := Decimal (d:Decimal.decimal) | Hexadecimal (h:Hexadecimal.hexadecimal).",
    "Register uint as num.num_uint.type.",
    "Register int as num.num_int.type.",
    "Register number as num.number.type.",
    "Definition uint_of_uint (i:uint) := i.",
    "Definition int_of_int (i:int) := i.",
    "End Number.",
    "Inductive byte : Set := " + nstr_test_byte_names().join(" | ") + ".",
    "Register byte as core.byte.type.",
  ]
}

///|
/// A new compilation unit [name] with the plugin and the prelude; [f] runs
/// in it, then the grammar and the state are restored (tests share the
/// process).
fn nstr_test_with(name : String, f : (NstrT) -> Unit raise) -> Unit raise {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  @library.Lib::init()
  @vernac.start_library(@kernel.DirPath::make([name]))
  @vernac.OpaquesSummary::init()
  let t = { st: @vernac.freeze_full_state(), }
  for s in nstr_test_prelude() {
    ignore(t.run(s)) catch {
      e => fail("\{s}: " + nstr_test_msg(e))
    }
  }
  f(t)
}

///|
test "number notation: Number.uint, decimal and hexadecimal" {
  nstr_test_with("NstrUint", t => {
    inspect(
      t.script([
        "Declare Scope num_uint_scope.", "Delimit Scope num_uint_scope with uint.",
        "Number Notation Number.uint Number.uint_of_uint Number.uint_of_uint : num_uint_scope.",
        "Check 12%uint.", "Check 0x1a%uint.", "Check Number.UIntDecimal (Decimal.D1 (Decimal.D2 Decimal.Nil)).",
        "Check Number.UIntHexadecimal (Hexadecimal.D1 (Hexadecimal.Da Hexadecimal.Nil)).",
        "Open Scope num_uint_scope.", "Check 007.", "Check (-1).", "Check 1.5.",
      ]),
      content=(
        #|Check 12%uint. => |12%uint
        #|     : Number.uint
        #|Check 0x1a%uint. => |0x1a%uint
        #|     : Number.uint
        #|Check Number.UIntDecimal (Decimal.D1 (Decimal.D2 Decimal.Nil)). => |12%uint
        #|     : Number.uint
        #|Check Number.UIntHexadecimal (Hexadecimal.D1 (Hexadecimal.Da Hexadecimal.Nil)). => |0x1a%uint
        #|     : Number.uint
        #|Check 007. => |007
        #|     : Number.uint
        #|Check (-1). => error: [7-9] Cannot interpret this number as a value of type Number.uint
        #|Check 1.5. => error: [6-9] Cannot interpret this number as a value of type Number.uint
      ),
    )
  })
}

///|
/// A nat-like type with a decimal notation (parsing with [of_uint], big
/// endian; printing with [to_uint], through a little-endian successor).
fn nstr_test_mynat() -> Array[String] {
  [
    "Inductive mynat := Z | Su (n : mynat).", "Import Decimal.", "Fixpoint mul10 (n : mynat) : mynat := match n with Z => Z | Su p => Su (Su (Su (Su (Su (Su (Su (Su (Su (Su (mul10 p)))))))))) end.",
    "Fixpoint plus (n m : mynat) : mynat := match n with Z => m | Su p => Su (plus p m) end.",
    "Fixpoint of_uint_acc (d : uint) (acc : mynat) : mynat := match d with Nil => acc | D0 d => of_uint_acc d (mul10 acc) | D1 d => of_uint_acc d (Su (mul10 acc)) | D2 d => of_uint_acc d (Su (Su (mul10 acc))) | D3 d => of_uint_acc d (Su (Su (Su (mul10 acc)))) | D4 d => of_uint_acc d (Su (Su (Su (Su (mul10 acc))))) | D5 d => of_uint_acc d (Su (Su (Su (Su (Su (mul10 acc)))))) | D6 d => of_uint_acc d (Su (Su (Su (Su (Su (Su (mul10 acc))))))) | D7 d => of_uint_acc d (Su (Su (Su (Su (Su (Su (Su (mul10 acc)))))))) | D8 d => of_uint_acc d (Su (Su (Su (Su (Su (Su (Su (Su (mul10 acc))))))))) | D9 d => of_uint_acc d (Su (Su (Su (Su (Su (Su (Su (Su (Su (mul10 acc)))))))))) end.",
    "Definition of_uint (d : Number.uint) : option mynat := match d with Number.UIntDecimal d => Some (of_uint_acc d Z) | Number.UIntHexadecimal _ => None end.",
    "Fixpoint lsucc (d : uint) : uint := match d with Nil => D1 Nil | D0 d => D1 d | D1 d => D2 d | D2 d => D3 d | D3 d => D4 d | D4 d => D5 d | D5 d => D6 d | D6 d => D7 d | D7 d => D8 d | D8 d => D9 d | D9 d => D0 (lsucc d) end.",
    "Fixpoint rev_app (d acc : uint) : uint := match d with Nil => acc | D0 d => rev_app d (D0 acc) | D1 d => rev_app d (D1 acc) | D2 d => rev_app d (D2 acc) | D3 d => rev_app d (D3 acc) | D4 d => rev_app d (D4 acc) | D5 d => rev_app d (D5 acc) | D6 d => rev_app d (D6 acc) | D7 d => rev_app d (D7 acc) | D8 d => rev_app d (D8 acc) | D9 d => rev_app d (D9 acc) end.",
    "Fixpoint to_little (n : mynat) : uint := match n with Z => D0 Nil | Su n => lsucc (to_little n) end.",
    "Definition to_uint (n : mynat) : Number.uint := Number.UIntDecimal (rev_app (to_little n) Nil).",
    "Declare Scope mynat_scope.", "Delimit Scope mynat_scope with mynat.",
  ]
}

///|
test "number notation: a nat-like type through Decimal.uint" {
  nstr_test_with("NstrMynat", t => {
    inspect(t.script(nstr_test_mynat()), content="")
    inspect(
      t.script([
        "Number Notation mynat of_uint to_uint : mynat_scope.", "Check 12%mynat.",
        "Check Su (Su (Su Z)).", "Check plus 7%mynat 5%mynat.", "Eval compute in plus 7%mynat 5%mynat.",
        "Check 0x1%mynat.", "Check (-3)%mynat.", "Open Scope mynat_scope.", "Check Su (Su Z).",
        "Definition f (n : mynat) := match n with 2 => true | _ => false end.", "Print f.",
      ]),
      content=(
        #|Check 12%mynat. => |12%mynat
        #|     : mynat
        #|Check Su (Su (Su Z)). => |3%mynat
        #|     : mynat
        #|Check plus 7%mynat 5%mynat. => |plus 7%mynat 5%mynat
        #|     : mynat
        #|Eval compute in plus 7%mynat 5%mynat. => |     = 12%mynat
        #|     : mynat
        #|Check 0x1%mynat. => error: [6-9] Cannot interpret this number as a value of type mynat
        #|Check (-3)%mynat. => error: [7-9] Cannot interpret this number as a value of type mynat
        #|Check Su (Su Z). => |2
        #|     : mynat
        #|Print f. => |f =
        #|fun n : mynat => match n with
        #|                 | 2 => true
        #|                 | _ => false
        #|                 end
        #|     : mynat -> bool
        #|
        #|Arguments f n
      ),
    )
  })
}

///|
test "number notation: option targets and errors (NumberNotations.v Test3, Test4, Test10)" {
  nstr_test_with("NstrErrors", t => {
    inspect(t.script(nstr_test_mynat()), content="")
    inspect(
      t.script([
        "Inductive silly := SILLY (v : Number.uint) (f : forall A, A -> A).", "Definition to_silly (v : Number.uint) := SILLY v (fun _ x => x).",
        "Definition of_silly (v : silly) := match v with SILLY v _ => v end.", "Declare Scope silly_scope.",
        "Number Notation silly to_silly of_silly : silly_scope.", "Delimit Scope silly_scope with silly.",
        "Check 1%silly.", "Definition to_unit (v : Number.uint) : option unit := match v with Number.UIntDecimal (D0 Nil) => Some tt | _ => None end.",
        "Definition of_unit (v : unit) : Number.uint := Number.UIntDecimal (D0 Nil).",
        "Declare Scope uto.", "Number Notation unit to_unit of_unit : uto.", "Delimit Scope uto with uto.",
        "Check let v := 0%uto in v : unit.", "Check 1%uto.", "Check (-1)%uto.", "Declare Scope unit_scope.",
        "Declare Scope unit2_scope.", "Number Notation unit to_unit of_unit (abstract after 0) : unit_scope.",
        "Set Warnings \"+abstract-large-number-no-op\".", "Number Notation unit to_unit of_unit (abstract after 0) : unit2_scope.",
        "Definition of_any_uint (v : Number.uint) := tt.", "Number Notation unit of_any_uint of_unit (abstract after 0) : unit2_scope.",
        "Set Warnings \"abstract-large-number-no-op\".",
      ]),
      content=(
        #|Check 1%silly. => error: [6-7] Unexpected term (fun (A : Type) (x : A) => x) while parsing a number
        #|notation.
        #|Check let v := 0%uto in v : unit. => |let v := 0%uto in v : unit
        #|     : unit
        #|Check 1%uto. => error: [6-7] Cannot interpret this number as a value of type unit
        #|Check (-1)%uto. => error: [7-9] Cannot interpret this number as a value of type unit
        #|Number Notation unit to_unit of_unit (abstract after 0) : unit_scope. => Warning: |The 'abstract after' directive has no effect when the parsing function
        #|(to_unit) targets an option type.
        #|[abstract-large-number-no-op,numbers,default]
        #|Number Notation unit to_unit of_unit (abstract after 0) : unit2_scope. => error: [0-70] The 'abstract after' directive has no effect when the parsing function
        #|(to_unit) targets an option type.
        #|[abstract-large-number-no-op,numbers,default]
      ),
    )
    inspect(
      t.script([
        "Declare Scope s.", "Number Notation mynat to_uint of_uint : s.", "Number Notation mynat of_uint of_uint : s.",
        "Number Notation mynat of_uint to_uint (warning after 10, abstract after 10) : s.",
        "Number Notation mynat of_uint to_uint (via mynat mapping [Z => Z], via mynat mapping [Z => Z]) : s.",
        "Number Notation mynat of_uint to_uint (via mynat mapping [Z => Z], abstract after 10) : s.",
        "Number Notation nonexistent of_uint to_uint : s.", "Number Notation mynat of_uint nonexistent : s.",
        "Number Notation mynat of_uint to_uint : nonexistent_scope.", "Number Notation mynat of_uint to_uint (warning after 100) : s.",
        "Delimit Scope s with s.", "Check 12%s.", "Check 200%s.",
      ]),
      content=(
        #|Number Notation mynat to_uint of_uint : s. => error: [0-42] to_uint should go from Number.int to mynat or (option mynat), or (result mynat _).
        #|Instead of Number.int, the types Number.uint or Z or PrimInt63.pos_neg_int63
        #|or PrimFloat.float or Number.number could be used (you may need to require
        #|BinNums or Number or PrimInt63 or PrimFloat first).
        #|Number Notation mynat of_uint of_uint : s. => error: [0-42] of_uint should go from mynat to Number.int or (option Number.int), or (result Number.int _).
        #|Instead of Number.int, the types Number.uint or Z or PrimInt63.pos_neg_int63
        #|or PrimFloat.float or Number.number could be used (you may need to require
        #|BinNums or Number or PrimInt63 or PrimFloat first).
        #|Number Notation mynat of_uint to_uint (warning after 10, abstract after 10) : s. => error: [0-80] Multiple 'warning after' or 'abstract after' options.
        #|Number Notation mynat of_uint to_uint (via mynat mapping [Z => Z], via mynat mapping [Z => Z]) : s. => error: [0-99] Multiple 'via' options.
        #|Number Notation mynat of_uint to_uint (via mynat mapping [Z => Z], abstract after 10) : s. => error: [0-90] 'via' and 'abstract' cannot be used together.
        #|Number Notation nonexistent of_uint to_uint : s. => error: [16-27] The reference nonexistent was not found in the current environment.
        #|Number Notation mynat of_uint nonexistent : s. => error: [30-41] The reference nonexistent was not found in the current environment.
        #|Number Notation mynat of_uint to_uint : nonexistent_scope. => Warning: |Declaring a scope implicitly is deprecated; use in advance an explicit
        #|"Declare Scope nonexistent_scope.".
        #|[undeclared-scope,deprecated-since-8.10,deprecated,default]
        #|Check 12%s. => |12%s
        #|     : mynat
        #|Check 200%s. => Warning: |Stack overflow or segmentation fault happens when working with large numbers
        #|in mynat (threshold may vary depending on your system limits and on the
        #|command executed). [large-number,numbers,default]
        #||200%s
        #|     : mynat
      ),
    )
  })
}

///|
/// [I] of NumberNotations.v (Test via) with small conversion functions.
fn nstr_test_via_prelude() -> Array[String] {
  [
    "Inductive I := Iempty : I | Iunit : I | Isum : I -> I -> I.", "Import Decimal.",
    "Definition of_uint (x : Number.uint) : I := match x with Number.UIntDecimal (D1 Nil) => Iunit | Number.UIntDecimal (D2 Nil) => Isum Iunit Iunit | Number.UIntDecimal (D3 Nil) => Isum Iunit (Isum Iunit Iunit) | _ => Iempty end.",
    "Fixpoint count (i : I) : nat := match i with Iempty => O | Iunit => S O | Isum i1 i2 => add (count i1) (count i2) end.",
    "Definition to_uint (x : I) : Number.uint := Number.UIntDecimal (match count x with O => D0 Nil | S O => D1 Nil | S (S O) => D2 Nil | _ => D3 Nil end).",
    "Abbreviation nSet := (Set) (only parsing).", "Declare Scope type_scope.",
  ]
}

///|
test "number notation: via (NumberNotations.v)" {
  nstr_test_with("NstrVia", t => {
    inspect(t.script(nstr_test_via_prelude()), content="")
    inspect(
      t.script([
        "Number Notation nSet of_uint to_uint (via I mapping [Empty_set => Iempty, unit => Iunit, sum => Isum]) : type_scope.",
        "Open Scope type_scope.", "Check Empty_set.", "Check unit.", "Check sum unit unit.",
        "Check sum unit (sum unit unit).", "Set Printing All.", "Check 0.", "Check 1.",
        "Check 2.", "Check 3.", "Unset Printing All.", "Number Notation nSet of_uint to_uint (via I mapping [Empty_set => Iempty, unit => Iunit]) : type_scope.",
        "Number Notation nSet of_uint to_uint (via I mapping [Empty_set => Iempty, unit => Iunit, sum => Isum, unit => Iunit]) : type_scope.",
        "Number Notation nSet of_uint to_uint (via add mapping [Empty_set => Iempty, unit => Iunit, sum => Isum]) : type_scope.",
        "Number Notation nSet of_uint to_uint (via I mapping [Empty_set => Iempty, unit => add, sum => Isum]) : type_scope.",
        "Number Notation nSet of_uint to_uint (via I mapping [Empty_set => O, unit => S]) : type_scope.",
      ]),
      content=(
        #|Check Empty_set. => |0
        #|     : Set
        #|Check unit. => |1
        #|     : Set
        #|Check sum unit unit. => |2
        #|     : Set
        #|Check sum unit (sum unit unit). => |3
        #|     : Set
        #|Check 0. => |Empty_set
        #|     : Set
        #|Check 1. => |unit
        #|     : Set
        #|Check 2. => |sum unit unit
        #|     : Set
        #|Check 3. => |sum unit (sum unit unit)
        #|     : Set
        #|Number Notation nSet of_uint to_uint (via I mapping [Empty_set => Iempty, unit => Iunit]) : type_scope. => error: [0-103] Missing mapping for constructor Isum.
        #|Number Notation nSet of_uint to_uint (via I mapping [Empty_set => Iempty, unit => Iunit, sum => Isum, unit => Iunit]) : type_scope. => error: [110-115] Iunit was already mapped to unit and cannot be remapped to unit.
        #|Number Notation nSet of_uint to_uint (via add mapping [Empty_set => Iempty, unit => Iunit, sum => Isum]) : type_scope. => error: [42-45] add is not an inductive type.
        #|Number Notation nSet of_uint to_uint (via I mapping [Empty_set => Iempty, unit => add, sum => Isum]) : type_scope. => error: [82-85] add is not a constructor of an inductive type.
        #|Number Notation nSet of_uint to_uint (via I mapping [Empty_set => O, unit => S]) : type_scope. => error: [0-94] Missing mapping for constructor Iempty.
      ),
    )
    // Upstream's NumberNotations.out prints "Expected type is: (I' -> I' ->
    // I')", i.e. there Retyping gives the unapplied template inductive [sum]
    // the type Set -> Set -> Set (mapped to I' by [ty2ind]); here it gives
    // Type@{sum.u0} -> Type@{sum.u1} -> ..., from the template default
    // universes of the lower packages (not investigated further: outside
    // this plugin).
    inspect(
      t.script([
        "Inductive I' := I'empty : I' | I'unit : I' | I'sum : I -> I' -> I'.", "Definition of_uint' (x : Number.uint) : I' := I'empty.",
        "Definition to_uint' (x : I') : Number.uint := Number.UIntDecimal Decimal.Nil.",
        "Number Notation nSet of_uint' to_uint' (via I' mapping [Empty_set => I'empty, unit => I'unit, sum => I'sum]) : type_scope.",
        "Number Notation nSet of_uint to_uint (via I mapping [Empty_set => Iempty, O => Iunit, sum => Isum]) : type_scope.",
      ]),
      content=(
        #|Number Notation nSet of_uint' to_uint' (via I' mapping [Empty_set => I'empty, unit => I'unit, sum => I'sum]) : type_scope. => [101-106] Warning: |Type of I'sum seems incompatible with the type of sum.
        #|Expected type is: (Type -> Type -> I') instead of 
        #|(I -> I' -> I'). This might yield ill typed terms when using the notation.
        #|[via-type-mismatch,numbers,default]
        #|Number Notation nSet of_uint to_uint (via I mapping [Empty_set => Iempty, O => Iunit, sum => Isum]) : type_scope. => [74-75] Warning: |I was already mapped to Set, mapping it also to
        #|nat might yield ill typed terms when using the notation.
        #|[via-type-remapping,numbers,default]
        #|[79-84] Warning: |Type of Iunit seems incompatible with the type of O. Expected type is: I
        #|instead of I. This might yield ill typed terms when using the notation.
        #|[via-type-mismatch,numbers,default]
      ),
    )
  })
}

///|
test "string notation: list byte and byte" {
  nstr_test_with("NstrString", t => {
    inspect(
      t.script([
        "Inductive str := Str (l : list byte).", "Definition to_str (l : list byte) : str := Str l.",
        "Definition of_str (s : str) : list byte := match s with Str l => l end.",
        "Declare Scope str_scope.", "Delimit Scope str_scope with str.", "String Notation str to_str of_str : str_scope.",
        "Check \"ab\"%str.", "Check Str (cons x61 (cons x62 nil)).", "Check \"\"%str.",
        "Definition to_byte (b : byte) : option byte := match b with x00 => None | _ => Some b end.",
        "Definition of_byte (b : byte) : byte := b.", "Declare Scope byte_scope.",
        "Delimit Scope byte_scope with byte.", "String Notation byte to_byte of_byte : byte_scope.",
        "Check \"a\"%byte.", "Check x7a.", "Check \"ab\"%byte.", "Check \"\"%byte.",
        "Open Scope byte_scope.", "Check x7a.", "String Notation str of_str to_str : str_scope.",
        "String Notation str to_str to_str : str_scope.",
      ]),
      content=(
        #|Check "ab"%str. => |"ab"%str
        #|     : str
        #|Check Str (cons x61 (cons x62 nil)). => |"ab"%str
        #|     : str
        #|Check ""%str. => |""%str
        #|     : str
        #|Check "a"%byte. => |"a"%byte
        #|     : byte
        #|Check x7a. => |"z"%byte
        #|     : byte
        #|Check "ab"%byte. => error: [6-10] Expects a single character or a three-digit ASCII code.
        #|Check ""%byte. => error: [6-8] Expects a single character or a three-digit ASCII code.
        #|Check x7a. => |"z"
        #|     : byte
        #|String Notation str of_str to_str : str_scope. => error: [0-46] of_str should go from Byte.byte, (list Byte.byte), or PrimString.string to str or (option str), or (result str _).
        #|String Notation str to_str to_str : str_scope. => error: [0-46] to_str should go from str to T or (option T) or (result T _), where T is
        #|either Byte.byte, (list Byte.byte), or PrimString.string.
      ),
    )
  })
}
