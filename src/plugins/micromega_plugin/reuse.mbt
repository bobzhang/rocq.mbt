// Not in upstream: the modules of the rocq-micromega-plugin package that
// are identical to Rocq's plugins/micromega (vect, itv, polynomial,
// linsolve, simplex; and micromega, mutils, numCompat, sos, sos_lib,
// sos_types of micromega_core) are not copied: this package uses the
// MoonBit ports of src/plugins/micromega and src/plugins/micromega_core
// (see PORTING.md, "Plugins"). The names that the copied modules
// (coq_micromega) use unqualified are brought into scope here.

///|
using @micromega {
  type Certificate,
  type CertificateRes,
  type ZRes,
  type QRes,
  type Simplex,
}
