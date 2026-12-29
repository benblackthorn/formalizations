module

public import Cyc22BandEight64FullSignedBank
public import Cyc22BandEight64NoHoleEqualMeanRankLower
public import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

open Polynomial
open scoped BigOperators

noncomputable section

local notation "F₆₇" => ZMod 67
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  (prime67)
attribute [local instance] prime67

/-- Complement of row 1 and column 2 (zero based). -/
@[expose] def minorRow : Fin 7 → Fin 8 := ![0,2,3,4,5,6,7]
/-- Seven selected columns omitting column two. -/
@[expose] def minorCol : Fin 7 → Fin 8 := ![0,1,3,4,5,6,7]

/-- Seven-term sum using the selected minor over the field at 67. -/
@[expose] def minorSlot (a b : Fin 8 → ℕ) (D : Matrix (Fin 7) (Fin 7) F₆₇)
    (i j : Fin 7) : F₆₇ :=
  ∑ k : Fin 7, bank (9 : F₆₇) a b (minorRow i) (minorCol k) * D k j

private theorem eval_minor {R : Type*} [CommRing R] (t : R) (a b : Fin 8 → ℕ) :
    aeval t ((bank (X : ℤ[X]) a b).submatrix minorRow minorCol).det =
      ((bank t a b).submatrix minorRow minorCol).det := by
  let f := (aeval t : ℤ[X] →ₐ[ℤ] R).toRingHom
  change f ((bank (X : ℤ[X]) a b).submatrix minorRow minorCol).det = _
  rw [RingHom.map_det_submatrix]
  change ((f.mapMatrix (bank (X : ℤ[X]) a b)).submatrix minorRow minorCol).det = _
  rw [bank_map,show f X = t from aeval_X t]

/-- A right inverse is checked on the actual signed submatrix at nine.
Its nonvanishing transfers to every prescribed primitive eleventh root. -/
theorem signed_lower {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) (a b : Fin 8 → ℕ)
    (D : Matrix (Fin 7) (Fin 7) F₆₇)
    (hd : ∀ i j, minorSlot a b D i j = if i = j then 1 else 0) :
    7 ≤ (bank ξ a b).rank := by
  have one : (bank (9 : F₆₇) a b).submatrix minorRow minorCol * D = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact hd i j
  have split := Matrix.det_ne_zero_of_right_inverse one
  have nz : ((bank ξ a b).submatrix minorRow minorCol).det ≠ 0 := by
    rw [← eval_minor]
    exact split_nonzero hξ _ (by rw [eval_minor]; exact split)
  have lower := Matrix.rank_submatrix_le (bank ξ a b) minorRow minorCol
  rw [Matrix.rank_of_det_ne_zero nz,Fintype.card_fin] at lower
  exact lower

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
