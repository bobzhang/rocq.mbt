// Port of kernel/genOpcodeFiles.ml: the opcodes of the VM (vmopcodes.ml,
// rocq_instruct.h) and their arities (rocq_arity.h). [STOP] is the last
// opcode; arity -1 marks the opcodes with a variable number of operands
// (SWITCH, CLOSUREREC, CLOSURECOFIX), see [vm_instr_size].

///|
pub const OP_ACC0 : Int = 0

///|
pub const OP_ACC1 : Int = 1

///|
pub const OP_ACC2 : Int = 2

///|
pub const OP_ACC3 : Int = 3

///|
pub const OP_ACC4 : Int = 4

///|
pub const OP_ACC5 : Int = 5

///|
pub const OP_ACC6 : Int = 6

///|
pub const OP_ACC7 : Int = 7

///|
pub const OP_ACC : Int = 8

///|
pub const OP_PUSH : Int = 9

///|
pub const OP_PUSHACC1 : Int = 10

///|
pub const OP_PUSHACC2 : Int = 11

///|
pub const OP_PUSHACC3 : Int = 12

///|
pub const OP_PUSHACC4 : Int = 13

///|
pub const OP_PUSHACC5 : Int = 14

///|
pub const OP_PUSHACC6 : Int = 15

///|
pub const OP_PUSHACC7 : Int = 16

///|
pub const OP_PUSHACC : Int = 17

///|
pub const OP_PUSHACCMANY : Int = 18

///|
pub const OP_POP : Int = 19

///|
pub const OP_ENVACC0 : Int = 20

///|
pub const OP_ENVACC1 : Int = 21

///|
pub const OP_ENVACC2 : Int = 22

///|
pub const OP_ENVACC3 : Int = 23

///|
pub const OP_ENVACC : Int = 24

///|
pub const OP_PUSHENVACC0 : Int = 25

///|
pub const OP_PUSHENVACC1 : Int = 26

///|
pub const OP_PUSHENVACC2 : Int = 27

///|
pub const OP_PUSHENVACC3 : Int = 28

///|
pub const OP_PUSHENVACC : Int = 29

///|
pub const OP_PUSHENVACCMANY : Int = 30

///|
pub const OP_PUSH_RETADDR : Int = 31

///|
pub const OP_APPLY : Int = 32

///|
pub const OP_APPLY1 : Int = 33

///|
pub const OP_APPLY2 : Int = 34

///|
pub const OP_APPLY3 : Int = 35

///|
pub const OP_APPLY4 : Int = 36

///|
pub const OP_APPTERM : Int = 37

///|
pub const OP_APPTERM1 : Int = 38

///|
pub const OP_APPTERM2 : Int = 39

///|
pub const OP_APPTERM3 : Int = 40

///|
pub const OP_RETURN : Int = 41

///|
pub const OP_RESTART : Int = 42

///|
pub const OP_GRAB : Int = 43

///|
pub const OP_GRABREC : Int = 44

///|
pub const OP_CLOSURE : Int = 45

///|
pub const OP_CLOSUREREC : Int = 46

///|
pub const OP_CLOSURECOFIX : Int = 47

///|
pub const OP_OFFSETCLOSURE0 : Int = 48

///|
pub const OP_OFFSETCLOSURE1 : Int = 49

///|
pub const OP_OFFSETCLOSURE : Int = 50

///|
pub const OP_PUSHOFFSETCLOSURE0 : Int = 51

///|
pub const OP_PUSHOFFSETCLOSURE1 : Int = 52

///|
pub const OP_PUSHOFFSETCLOSURE : Int = 53

///|
pub const OP_GETGLOBAL : Int = 54

///|
pub const OP_PUSHGETGLOBAL : Int = 55

///|
pub const OP_MAKEBLOCK : Int = 56

///|
pub const OP_MAKEBLOCK1 : Int = 57

///|
pub const OP_MAKEBLOCK2 : Int = 58

///|
pub const OP_MAKEBLOCK3 : Int = 59

///|
pub const OP_MAKEBLOCK4 : Int = 60

///|
pub const OP_SWITCH : Int = 61

///|
pub const OP_PUSHFIELDS : Int = 62

///|
pub const OP_GETFIELD0 : Int = 63

///|
pub const OP_GETFIELD1 : Int = 64

///|
pub const OP_GETFIELD : Int = 65

///|
pub const OP_SETFIELD : Int = 66

///|
pub const OP_PROJ : Int = 67

///|
pub const OP_ENSURESTACKCAPACITY : Int = 68

///|
pub const OP_CONST0 : Int = 69

///|
pub const OP_CONST1 : Int = 70

///|
pub const OP_CONST2 : Int = 71

///|
pub const OP_CONST3 : Int = 72

///|
pub const OP_CONSTINT : Int = 73

///|
pub const OP_PUSHCONST0 : Int = 74

///|
pub const OP_PUSHCONST1 : Int = 75

///|
pub const OP_PUSHCONST2 : Int = 76

///|
pub const OP_PUSHCONST3 : Int = 77

///|
pub const OP_PUSHCONSTINT : Int = 78

///|
pub const OP_ACCUMULATE : Int = 79

///|
pub const OP_MAKESWITCHBLOCK : Int = 80

///|
pub const OP_MAKEACCU : Int = 81

///|
pub const OP_SUBSTINSTANCE : Int = 82

///|
pub const OP_BRANCH : Int = 83

///|
pub const OP_CHECKADDINT63 : Int = 84

///|
pub const OP_CHECKADDCINT63 : Int = 85

///|
pub const OP_CHECKADDCARRYCINT63 : Int = 86

///|
pub const OP_CHECKSUBINT63 : Int = 87

///|
pub const OP_CHECKSUBCINT63 : Int = 88

///|
pub const OP_CHECKSUBCARRYCINT63 : Int = 89

///|
pub const OP_CHECKMULINT63 : Int = 90

///|
pub const OP_CHECKMULCINT63 : Int = 91

///|
pub const OP_CHECKDIVINT63 : Int = 92

///|
pub const OP_CHECKMODINT63 : Int = 93

///|
pub const OP_CHECKDIVSINT63 : Int = 94

///|
pub const OP_CHECKMODSINT63 : Int = 95

///|
pub const OP_CHECKDIVEUCLINT63 : Int = 96

///|
pub const OP_CHECKDIV21INT63 : Int = 97

///|
pub const OP_CHECKLXORINT63 : Int = 98

///|
pub const OP_CHECKLORINT63 : Int = 99

///|
pub const OP_CHECKLANDINT63 : Int = 100

///|
pub const OP_CHECKLSLINT63 : Int = 101

///|
pub const OP_CHECKLSRINT63 : Int = 102

///|
pub const OP_CHECKASRINT63 : Int = 103

///|
pub const OP_CHECKADDMULDIVINT63 : Int = 104

///|
pub const OP_CHECKEQINT63 : Int = 105

///|
pub const OP_CHECKLTINT63 : Int = 106

///|
pub const OP_CHECKLEINT63 : Int = 107

///|
pub const OP_CHECKLTSINT63 : Int = 108

///|
pub const OP_CHECKLESINT63 : Int = 109

///|
pub const OP_CHECKCOMPAREINT63 : Int = 110

///|
pub const OP_CHECKCOMPARESINT63 : Int = 111

///|
pub const OP_CHECKHEAD0INT63 : Int = 112

///|
pub const OP_CHECKTAIL0INT63 : Int = 113

///|
pub const OP_CHECKOPPFLOAT : Int = 114

///|
pub const OP_CHECKABSFLOAT : Int = 115

///|
pub const OP_CHECKEQFLOAT : Int = 116

///|
pub const OP_CHECKLTFLOAT : Int = 117

///|
pub const OP_CHECKLEFLOAT : Int = 118

///|
pub const OP_CHECKCOMPAREFLOAT : Int = 119

///|
pub const OP_CHECKEQUALFLOAT : Int = 120

///|
pub const OP_CHECKCLASSIFYFLOAT : Int = 121

///|
pub const OP_CHECKADDFLOAT : Int = 122

///|
pub const OP_CHECKSUBFLOAT : Int = 123

///|
pub const OP_CHECKMULFLOAT : Int = 124

///|
pub const OP_CHECKDIVFLOAT : Int = 125

///|
pub const OP_CHECKSQRTFLOAT : Int = 126

///|
pub const OP_CHECKFLOATOFINT63 : Int = 127

///|
pub const OP_CHECKFLOATNORMFRMANTISSA : Int = 128

///|
pub const OP_CHECKFRSHIFTEXP : Int = 129

///|
pub const OP_CHECKLDSHIFTEXP : Int = 130

///|
pub const OP_CHECKNEXTUPFLOAT : Int = 131

///|
pub const OP_CHECKNEXTDOWNFLOAT : Int = 132

///|
pub const OP_CHECKNEXTUPFLOATINPLACE : Int = 133

///|
pub const OP_CHECKNEXTDOWNFLOATINPLACE : Int = 134

///|
pub const OP_CHECKCAMLCALL2_1 : Int = 135

///|
pub const OP_CHECKCAMLCALL1 : Int = 136

///|
pub const OP_CHECKCAMLCALL2 : Int = 137

///|
pub const OP_CHECKCAMLCALL3 : Int = 138

///|
pub const OP_CHECKCAMLCALL3_1 : Int = 139

///|
pub const OP_STOP : Int = 140

///|
/// rocq_arity.h
pub let vm_opcode_arity : FixedArray[Int] = [
  0, // ACC0
  0, // ACC1
  0, // ACC2
  0, // ACC3
  0, // ACC4
  0, // ACC5
  0, // ACC6
  0, // ACC7
  1, // ACC
  0, // PUSH
  0, // PUSHACC1
  0, // PUSHACC2
  0, // PUSHACC3
  0, // PUSHACC4
  0, // PUSHACC5
  0, // PUSHACC6
  0, // PUSHACC7
  1, // PUSHACC
  2, // PUSHACCMANY
  1, // POP
  0, // ENVACC0
  0, // ENVACC1
  0, // ENVACC2
  0, // ENVACC3
  1, // ENVACC
  0, // PUSHENVACC0
  0, // PUSHENVACC1
  0, // PUSHENVACC2
  0, // PUSHENVACC3
  1, // PUSHENVACC
  2, // PUSHENVACCMANY
  1, // PUSH_RETADDR
  1, // APPLY
  0, // APPLY1
  0, // APPLY2
  0, // APPLY3
  0, // APPLY4
  2, // APPTERM
  1, // APPTERM1
  1, // APPTERM2
  1, // APPTERM3
  1, // RETURN
  0, // RESTART
  1, // GRAB
  1, // GRABREC
  2, // CLOSURE
  -1, // CLOSUREREC
  -1, // CLOSURECOFIX
  0, // OFFSETCLOSURE0
  0, // OFFSETCLOSURE1
  1, // OFFSETCLOSURE
  0, // PUSHOFFSETCLOSURE0
  0, // PUSHOFFSETCLOSURE1
  1, // PUSHOFFSETCLOSURE
  1, // GETGLOBAL
  1, // PUSHGETGLOBAL
  2, // MAKEBLOCK
  1, // MAKEBLOCK1
  1, // MAKEBLOCK2
  1, // MAKEBLOCK3
  1, // MAKEBLOCK4
  -1, // SWITCH
  1, // PUSHFIELDS
  0, // GETFIELD0
  0, // GETFIELD1
  1, // GETFIELD
  1, // SETFIELD
  1, // PROJ
  1, // ENSURESTACKCAPACITY
  0, // CONST0
  0, // CONST1
  0, // CONST2
  0, // CONST3
  1, // CONSTINT
  0, // PUSHCONST0
  0, // PUSHCONST1
  0, // PUSHCONST2
  0, // PUSHCONST3
  1, // PUSHCONSTINT
  0, // ACCUMULATE
  4, // MAKESWITCHBLOCK
  1, // MAKEACCU
  1, // SUBSTINSTANCE
  1, // BRANCH
  1, // CHECKADDINT63
  1, // CHECKADDCINT63
  1, // CHECKADDCARRYCINT63
  1, // CHECKSUBINT63
  1, // CHECKSUBCINT63
  1, // CHECKSUBCARRYCINT63
  1, // CHECKMULINT63
  1, // CHECKMULCINT63
  1, // CHECKDIVINT63
  1, // CHECKMODINT63
  1, // CHECKDIVSINT63
  1, // CHECKMODSINT63
  1, // CHECKDIVEUCLINT63
  1, // CHECKDIV21INT63
  1, // CHECKLXORINT63
  1, // CHECKLORINT63
  1, // CHECKLANDINT63
  1, // CHECKLSLINT63
  1, // CHECKLSRINT63
  1, // CHECKASRINT63
  1, // CHECKADDMULDIVINT63
  1, // CHECKEQINT63
  1, // CHECKLTINT63
  1, // CHECKLEINT63
  1, // CHECKLTSINT63
  1, // CHECKLESINT63
  1, // CHECKCOMPAREINT63
  1, // CHECKCOMPARESINT63
  1, // CHECKHEAD0INT63
  1, // CHECKTAIL0INT63
  1, // CHECKOPPFLOAT
  1, // CHECKABSFLOAT
  1, // CHECKEQFLOAT
  1, // CHECKLTFLOAT
  1, // CHECKLEFLOAT
  1, // CHECKCOMPAREFLOAT
  1, // CHECKEQUALFLOAT
  1, // CHECKCLASSIFYFLOAT
  1, // CHECKADDFLOAT
  1, // CHECKSUBFLOAT
  1, // CHECKMULFLOAT
  1, // CHECKDIVFLOAT
  1, // CHECKSQRTFLOAT
  1, // CHECKFLOATOFINT63
  1, // CHECKFLOATNORMFRMANTISSA
  1, // CHECKFRSHIFTEXP
  1, // CHECKLDSHIFTEXP
  1, // CHECKNEXTUPFLOAT
  1, // CHECKNEXTDOWNFLOAT
  1, // CHECKNEXTUPFLOATINPLACE
  1, // CHECKNEXTDOWNFLOATINPLACE
  2, // CHECKCAMLCALL2_1
  2, // CHECKCAMLCALL1
  2, // CHECKCAMLCALL2
  2, // CHECKCAMLCALL3
  2, // CHECKCAMLCALL3_1
  0, // STOP
]

///|
/// The names of the opcodes (for printing).
pub let vm_opcode_names : FixedArray[String] = [
  "ACC0",
  "ACC1",
  "ACC2",
  "ACC3",
  "ACC4",
  "ACC5",
  "ACC6",
  "ACC7",
  "ACC",
  "PUSH",
  "PUSHACC1",
  "PUSHACC2",
  "PUSHACC3",
  "PUSHACC4",
  "PUSHACC5",
  "PUSHACC6",
  "PUSHACC7",
  "PUSHACC",
  "PUSHACCMANY",
  "POP",
  "ENVACC0",
  "ENVACC1",
  "ENVACC2",
  "ENVACC3",
  "ENVACC",
  "PUSHENVACC0",
  "PUSHENVACC1",
  "PUSHENVACC2",
  "PUSHENVACC3",
  "PUSHENVACC",
  "PUSHENVACCMANY",
  "PUSH_RETADDR",
  "APPLY",
  "APPLY1",
  "APPLY2",
  "APPLY3",
  "APPLY4",
  "APPTERM",
  "APPTERM1",
  "APPTERM2",
  "APPTERM3",
  "RETURN",
  "RESTART",
  "GRAB",
  "GRABREC",
  "CLOSURE",
  "CLOSUREREC",
  "CLOSURECOFIX",
  "OFFSETCLOSURE0",
  "OFFSETCLOSURE1",
  "OFFSETCLOSURE",
  "PUSHOFFSETCLOSURE0",
  "PUSHOFFSETCLOSURE1",
  "PUSHOFFSETCLOSURE",
  "GETGLOBAL",
  "PUSHGETGLOBAL",
  "MAKEBLOCK",
  "MAKEBLOCK1",
  "MAKEBLOCK2",
  "MAKEBLOCK3",
  "MAKEBLOCK4",
  "SWITCH",
  "PUSHFIELDS",
  "GETFIELD0",
  "GETFIELD1",
  "GETFIELD",
  "SETFIELD",
  "PROJ",
  "ENSURESTACKCAPACITY",
  "CONST0",
  "CONST1",
  "CONST2",
  "CONST3",
  "CONSTINT",
  "PUSHCONST0",
  "PUSHCONST1",
  "PUSHCONST2",
  "PUSHCONST3",
  "PUSHCONSTINT",
  "ACCUMULATE",
  "MAKESWITCHBLOCK",
  "MAKEACCU",
  "SUBSTINSTANCE",
  "BRANCH",
  "CHECKADDINT63",
  "CHECKADDCINT63",
  "CHECKADDCARRYCINT63",
  "CHECKSUBINT63",
  "CHECKSUBCINT63",
  "CHECKSUBCARRYCINT63",
  "CHECKMULINT63",
  "CHECKMULCINT63",
  "CHECKDIVINT63",
  "CHECKMODINT63",
  "CHECKDIVSINT63",
  "CHECKMODSINT63",
  "CHECKDIVEUCLINT63",
  "CHECKDIV21INT63",
  "CHECKLXORINT63",
  "CHECKLORINT63",
  "CHECKLANDINT63",
  "CHECKLSLINT63",
  "CHECKLSRINT63",
  "CHECKASRINT63",
  "CHECKADDMULDIVINT63",
  "CHECKEQINT63",
  "CHECKLTINT63",
  "CHECKLEINT63",
  "CHECKLTSINT63",
  "CHECKLESINT63",
  "CHECKCOMPAREINT63",
  "CHECKCOMPARESINT63",
  "CHECKHEAD0INT63",
  "CHECKTAIL0INT63",
  "CHECKOPPFLOAT",
  "CHECKABSFLOAT",
  "CHECKEQFLOAT",
  "CHECKLTFLOAT",
  "CHECKLEFLOAT",
  "CHECKCOMPAREFLOAT",
  "CHECKEQUALFLOAT",
  "CHECKCLASSIFYFLOAT",
  "CHECKADDFLOAT",
  "CHECKSUBFLOAT",
  "CHECKMULFLOAT",
  "CHECKDIVFLOAT",
  "CHECKSQRTFLOAT",
  "CHECKFLOATOFINT63",
  "CHECKFLOATNORMFRMANTISSA",
  "CHECKFRSHIFTEXP",
  "CHECKLDSHIFTEXP",
  "CHECKNEXTUPFLOAT",
  "CHECKNEXTDOWNFLOAT",
  "CHECKNEXTUPFLOATINPLACE",
  "CHECKNEXTDOWNFLOATINPLACE",
  "CHECKCAMLCALL2_1",
  "CHECKCAMLCALL1",
  "CHECKCAMLCALL2",
  "CHECKCAMLCALL3",
  "CHECKCAMLCALL3_1",
  "STOP",
]
