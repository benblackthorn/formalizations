module

public import Cyc22CapWave

/-! The split row, with physical residue differences measured from the first missing column. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

/-- Majority signal. Its indices are actual row residues, not their affine preimages. -/
@[expose] noncomputable def signal (q : C22ProjectiveRoot) (M : Finset F) (y : F)
    (C : F → ℂ) (w : F) : ℂ :=
  ∑ r ∈ M, C r * capWave q (w * (r-y))

/-- Minority column indicator in the offset coordinate w = residue minus z. -/
@[expose] noncomputable def digit (D : Finset F) (w : F) : ℂ :=
  if w ∈ D then 1 else 0

/-- The coefficient b belongs to the second minority row; it is not set to zero. -/
@[expose] noncomputable def residueError (q : C22ProjectiveRoot) (M D : Finset F)
    (y k : F) (C : F → ℂ) (b : ℂ) (w : F) : ℂ :=
  digit D w - signal q M y C w - b * (1 - 2 * digit D w) * capWave q (w*k)

/-- The signed identity after separating the two distinct rows at y. -/
@[expose] def OldEquations (q : C22ProjectiveRoot) (M D : Finset F)
    (y k l : F) (C : F → ℂ) (b : ℂ) : Prop :=
  ∀ w, w ≠ 0 → w ≠ l → residueError q M D y k C b w = 0

/-- t = y minus an actually missing row residue. -/
@[expose] def Missing (M : Finset F) (y k t : F) : Prop :=
  k + t ≠ 0 ∧ ∀ r ∈ M, r - y + t ≠ 0

/-- The original minority mask evaluated in a Fourier direction. -/
@[expose] noncomputable def moment (q : C22ProjectiveRoot) (D : Finset F) (t : F) : ℂ :=
  ∑ w : F, digit D w * capWave q (w*t)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
