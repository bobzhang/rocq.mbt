(** Extraction to MoonBit: mappings of basic types to MoonBit's builtin
    types (the analogue of ExtrOcamlBasic.v), for the MoonBit backend of
    extraction (plugin rocq-runtime.plugins.extraction_moonbit).

    Conventions of the custom extractions of the MoonBit backend:
    - a custom type may use [$0], [$1], ... for its arguments; otherwise
      the arguments are appended in brackets ([Option] gives [Option[A]]);
    - a constructor given as "" builds a tuple; a constructor that is an
      identifier is applied as [C(args)] and can be used in patterns;
      other constructors are expressions applied as [(e)(args)] and need a
      match function;
    - a match function [m] is called as [(m)(f1, ..., fn, x)], where [fi]
      is the curried function of the arguments of the i-th constructor
      ([fn(_) { ... }], taking [()], for a constant constructor);
    - a constant ([Extract Constant] / [Extract Inlined Constant]) takes
      as many arguments as its extracted type has arrows: [(e)(a1, ..., an)].
    The types used here (Bool, Option, Unit, tuples, Int) have a universal
    representation, so [Set Extraction MoonBit Universal] works with
    them. *)

Require Corelib.extraction.Extraction.
Declare ML Module "rocq-runtime.plugins.extraction_moonbit".

Extraction Language MoonBit.

Extract Inductive bool => "Bool" [ "true" "false" ].
Extract Inductive option => "Option" [ "Some" "None" ].
Extract Inductive unit => "Unit" [ "()" ].
Extract Inductive prod => "($0, $1)" [ "" ].

(** As in ExtrOcamlBasic: [sumbool] and [sumor] lose their logical
    contents. *)
Extract Inductive sumbool => "Bool" [ "true" "false" ].
Extract Inductive sumor => "Option" [ "Some" "None" ].

(** [comparison] is an [Int]: 0, -1 or 1. *)
Extract Inductive comparison => "Int" [ "0" "(-1)" "1" ]
  "(fn(fe, fl, fg, c : Int) { if c == 0 { fe(()) } else if c < 0 { fl(()) } else { fg(()) } })".

Extract Inlined Constant andb => "(fn(a : Bool, b : Bool) { a && b })".
Extract Inlined Constant orb => "(fn(a : Bool, b : Bool) { a || b })".
Extract Inlined Constant negb => "not".
