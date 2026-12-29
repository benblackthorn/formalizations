module

public import Cyc22PhysicalProjectiveDeconeAdapter

public section

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- The positive Fourier transform on the original labels and root. -/
@[expose] def c22ActualPositiveTransform (q : C22ProjectiveRoot) (w : Fin 22 → ℂ) : Fin 22 → ℂ :=
  fun a => ∑ j : Fin 22, w j * q.val ^ (j.val * a.val)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
end
