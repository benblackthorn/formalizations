module

public import Cyc22SquareFullCounts
public import Cyc22BandEight64NoHoleNativeTransport
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

open scoped BigOperators
open AdjFold.Twelve
local notation "keyResidue" => AdjFold.Twelve.residue
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

variable {U V : Shore} {a : Fin 2}

/-- Work with the signed matrix itself. No short key has to occur in
the long layer, and a residue may occur in both column layers. -/
theorem physical_rank (L : Orders U V a) (q : C22ProjectiveRoot) :
    (c22OrderedFourierMinor q U V).rank = (L.signed q).rank := by
  let R (i : Fin 8) := phase q (L.step * L.x i * L.center)
  let C (j : Fin 8) :=
    sign a (parity (L.cols j).val) * phase q (L.mid * keyResidue (L.cols j).val)
  have hr : (Matrix.diagonal R).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => phase_ne q _
  have hc : (Matrix.diagonal C).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (sign_ne a _) (phase_ne q _)
  have eq : (c22OrderedFourierMinor q U V).submatrix L.rows L.cols =
      Matrix.diagonal R * L.signed q * Matrix.diagonal C := by
    apply Matrix.ext
    intro i j
    have ex :
        phase q (keyResidue (L.rows i).val * keyResidue (L.cols j).val) =
          R i * phase q (L.mid * keyResidue (L.cols j).val) * phase q (L.x i * L.w j) := by
      unfold R
      rw [← phase_add,← phase_add]
      apply congrArg (phase q)
      rw [L.physical_row i]
      unfold Orders.w
      ring
    rw [Matrix.submatrix_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,entry,ex,L.row_tag]
    unfold Orders.signed C
    by_cases hi : i.val < 6
    · simp only [ite_eq_left hi]
      ring
    · simp only [ite_eq_right hi,sign_opp]
      ring
  rw [← Matrix.rank_submatrix _ L.rows L.cols,eq,
    Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hc,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hr]

theorem det_iff_rank_lt (A : Matrix (Fin 8) (Fin 8) ℂ) : A.det = 0 ↔ A.rank < 8 := by
  constructor
  · intro hz
    by_contra h
    have full : A.rank = Fintype.card (Fin 8) := by
      apply le_antisymm A.rank_le_height
      exact Nat.le_of_not_gt h
    have unit : IsUnit A := Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr full)
    exact (A.isUnit_iff_isUnit_det.mp unit).ne_zero hz
  · intro drop
    by_contra nz
    rw [Matrix.rank_of_det_ne_zero nz,Fintype.card_fin] at drop
    exact lt_irrefl _ drop

/-- The original positive ordered sites, not the determinant of a
different support. Fits is used in the reverse implication only. -/
theorem physical_iff (L : Orders U V a) (q : C22ProjectiveRoot) (fit : Fits (U,V)) :
    (U,V) ∈ positiveSites q 8 8 ↔ (L.signed q).det = 0 := by
  have hu : U.card = 8 := by simpa using (Fintype.card_congr L.rows).symm
  have hv : V.card = 8 := by simpa using (Fintype.card_congr L.cols).symm
  rw [det_iff_rank_lt,← physical_rank L q]
  constructor
  · intro pos
    unfold positiveSites at pos
    obtain ⟨_,_,h⟩ := Finset.mem_filter.mp pos
    rw [loss_sites] at h
    change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) at h
    omega
  · intro drop
    unfold positiveSites
    refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hu,hv⟩,fit,?_⟩
    rw [loss_sites]
    change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ)
    omega

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
