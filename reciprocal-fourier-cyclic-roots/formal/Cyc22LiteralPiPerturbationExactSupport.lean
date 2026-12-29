module

public import Mathlib.Algebra.Ring.Hom.Defs

public section

/-! A finite literal support can be made exact by one scalar perturbation. At each desired label
at most one scalar is bad. Over an infinite domain their finite union can be avoided. The common
multiplier π is in the reduction kernel, so every original coordinate has the same residue as
before. Nothing is asserted about locating a full-support direction. -/

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- Base vector perturbed by the full vector times the prime element and a scale. -/
@[expose] def c22PiPerturbation {A ι : Type*} [CommRing A]
    (π scale : A) (base full : ι → A) (i : ι) : A :=
  base i + (π * scale) * full i

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
