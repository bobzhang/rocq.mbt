// Unfolding heuristics for conversion (Environ.constant_depends_on,
// Environ.constant_higher_than, Environ.constant_definitional_height).

///|
fn collect_constant_dependencies(
  env : Env,
  // OCaml: a [Cmap] (keyed by the user names) of [Cset]s.
  cache : Map[KerName, @sorted_set.SortedSet[Constant]],
  kn : Constant,
) -> @sorted_set.SortedSet[Constant] {
  match cache.get(kn.user) {
    Some(d) => return d
    None => ()
  }
  // Guard against cycles (cannot happen in a well-formed environment).
  cache[kn.user] = @sorted_set.SortedSet([])
  let deps = match env.lookup_constant_opt(kn) {
    None => @sorted_set.SortedSet([])
    Some(body) =>
      match body.const_body {
        Def(c) => {
          let mut accu : @sorted_set.SortedSet[Constant] = @sorted_set.SortedSet([],
          )
          fn go(c : Constr) -> Unit {
            match c {
              Const(kn2, _) => {
                accu = accu.insert(kn2)
                accu = accu.union(
                  collect_constant_dependencies(env, cache, kn2),
                )
              }
              // (not in upstream: deep applications by a loop)
              App(_) => fold_app_spine(c => c, (_, c) => go(c), (), c)
              _ => iter_constr(go, c)
            }
          }

          go(c)
          accu
        }
        _ => @sorted_set.SortedSet([])
      }
  }
  cache[kn.user] = deps
  deps
}

///|
/// Environ.constant_dependencies: the constants a definition transitively
/// unfolds to.
pub fn Env::constant_dependencies(
  self : Env,
  kn : Constant,
) -> @sorted_set.SortedSet[Constant] {
  collect_constant_dependencies(self, Map([]), kn)
}

///|
pub fn Env::constant_depends_on(
  self : Env,
  cst1 : Constant,
  cst2 : Constant,
) -> Bool {
  self.constant_dependencies(cst1).contains(cst2)
}

///|
/// Environ.constant_definitional_height
pub fn Env::constant_definitional_height(
  self : Env,
  def : ConstantDef,
) -> Int32 {
  match def {
    Def(c) => {
      let mut acc = 0
      fn height(c : Constr) -> Unit {
        match c {
          Const(kn, _) => {
            let cb = self.lookup_constant(kn)
            let h = match cb.const_def_height {
              Some(h) => h
              None => 0
            }
            if h > acc {
              acc = h
            }
          }
          // (not in upstream: deep applications by a loop)
          App(_) => fold_app_spine(c => c, (_, c) => height(c), (), c)
          _ => iter_constr(height, c)
        }
      }

      height(c)
      1 + acc
    }
    _ => 0
  }
}

///|
pub fn Env::constant_higher_than(
  self : Env,
  kn1 : Constant,
  kn2 : Constant,
) -> Bool {
  let cb1 = self.lookup_constant(kn1)
  let cb2 = self.lookup_constant(kn2)
  match (cb1.const_def_height, cb2.const_def_height) {
    (Some(h1), Some(h2)) => h1 > h2
    (Some(_), None) => true
    _ => false
  }
}
