// Port of checker/checkFlags.ml.
//
// Deviations:
// - [enable_vm] is kept (set by -bytecode-compiler) but there is no VM in
//   the port (PORTING.md, Kernel: Casts): no bytecode is ever compiled or
//   run, whatever its value.

///|
/// [axiom_free] (-axiom-free)
pub let axiom_free : Ref[Bool] = Ref(false)

///|
/// [unsafe_flags]
pub(all) struct UnsafeFlags {
  unguarded : Bool
  nonpositive : Bool
  typeintype : Bool
  badelims : Bool
  indices_nomatter : Bool
  uip : Bool
} derive(Eq, Show)

///|
/// [flags_are_safe ~isind flags]: [Some unsafe] when some flag is unsafe.
pub fn flags_are_safe(
  isind~ : @kernel.MutualInductiveBody?,
  flags : @kernel.TypingFlags,
) -> UnsafeFlags? {
  let indices_nomatter = match isind {
    None => false
    Some(mib) =>
      !flags.indices_matter &&
      mib.mind_packets.iter().any(mip => mip.mind_relies_on_indices_not_mattering)
  }
  let unsafe_ = {
    unguarded: !flags.check_guarded,
    nonpositive: !flags.check_positive && isind is Some(_),
    typeintype: !flags.check_universes,
    badelims: !flags.check_eliminations,
    indices_nomatter,
    uip: flags.allow_uip && isind is Some(_),
  }
  if unsafe_.unguarded ||
    unsafe_.nonpositive ||
    unsafe_.typeintype ||
    unsafe_.badelims ||
    indices_nomatter ||
    unsafe_.uip {
    Some(unsafe_)
  } else {
    None
  }
}

///|
/// [set_local_flags flags env]
pub fn set_local_flags(
  flags : @kernel.TypingFlags,
  env : @kernel.Env,
) -> @kernel.Env {
  // Explicitly ignored flags are set to not change
  let envflags = env.typing_flags()
  let flags : @kernel.TypingFlags = {
    // These flags may be overridden
    check_guarded: flags.check_guarded,
    check_positive: flags.check_positive,
    check_universes: flags.check_universes,
    check_eliminations: flags.check_eliminations,
    conv_oracle: flags.conv_oracle,
    share_reduction: flags.share_reduction,
    unfold_dep_heuristic: flags.unfold_dep_heuristic,
    unfold_height_heuristic: flags.unfold_height_heuristic,
    allow_uip: flags.allow_uip,
    // These flags may not
    enable_VM: envflags.enable_VM,
    enable_native_compiler: envflags.enable_native_compiler,
    indices_matter: envflags.indices_matter,
    impredicative_set: envflags.impredicative_set,
    sprop_allowed: envflags.sprop_allowed,
  }
  env.set_typing_flags(flags)
}

///|
/// [enable_vm]: set from the -bytecode-compiler command line option.
pub let enable_vm : Ref[Bool] = Ref(false)
