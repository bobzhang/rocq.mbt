///|
/// The names of the files A and A_b in one package.
test "global names of two files" {
  mb_name_owners.val = @hashmap.HashMap([])
  inspect(mb_own_name("A", "a_b_c"), content="a_b_c")
  inspect(mb_own_name("A_b", "a_b_c"), content="a_b_c__m")
  inspect(mb_own_name("A", "a_b_c"), content="a_b_c")
  inspect(mb_own_name("A_b", "a_b_c"), content="a_b_c__m")
}
