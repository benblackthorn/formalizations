module

public import Cyc22TwelveFoldLabels
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace Fold

theorem annihilate {I : Type} [Fintype I] (hc : Fintype.card I = 4) (A B : I → ℚ) :
    ∃ f : I → ℚ, (∃ i, f i ≠ 0) ∧ (∑ i, f i) = 0 ∧
      (∑ i, f i * A i) = 0 ∧ (∑ i, f i * B i) = 0 := by
  classical
  let M : Matrix I (Fin 3) ℚ := fun i j =>
    if j = 0 then 1 else if j = 1 then A i else B i
  have h : ¬ LinearIndependent ℚ M.row := by
    intro hl
    have hh := M.rank_le_card_width
    rw [hl.rank_matrix,hc,Fintype.card_fin] at hh
    omega
  obtain ⟨f,hf,hn⟩ := Fintype.not_linearIndependent_iff.mp h
  have ha (j : Fin 3) : ∑ i, f i * M i j = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply, Matrix.row]
      using congrFun hf j
  refine ⟨f,hn,?_,?_,?_⟩
  · simpa [M] using ha 0
  · simpa [M] using ha 1
  · simpa [M] using ha 2

theorem four_no_slope {I : Type} [Fintype I] (q : C22ProjectiveRoot)
    (hc : Fintype.card I = 4) (A B : I → ℚ) (t : I → K) (ht : Function.Injective t)
    {z : K} {d e : ℂ}
    (hw : ∀ i, algebraMap ℚ ℂ (A i) - phase q z * algebraMap ℚ ℂ (B i) =
      d + e * phase q (t i)) : e = 0 := by
  by_contra hn
  obtain ⟨f,⟨i,hi⟩,hs,ha,hb⟩ := annihilate hc A B
  refine hi (injective_zero q t f ht hs ?_ i)
  apply mul_left_cancel₀ hn
  rw [mul_zero]
  calc
    _ = ∑ j, (algebraMap ℚ ℂ (f j * A j) -
        phase q z * algebraMap ℚ ℂ (f j * B j) - d * algebraMap ℚ ℂ (f j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul,map_mul]
      calc
        _ = algebraMap ℚ ℂ (f j) * ((d + e * phase q (t j)) - d) := by ring
        _ = _ := by rw [← hw j]; ring
    _ = 0 := by
      rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
        ← map_sum,← map_sum,← map_sum,ha,hb,hs,map_zero]
      ring

end Fold

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
