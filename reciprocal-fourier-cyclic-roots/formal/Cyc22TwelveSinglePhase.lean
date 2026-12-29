module

public import Cyc22TwelveFoldFour
public import Cyc22TwelveFoldDigits
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace SingleSeven

/-- Four distinct labels kill a phase lying in the rational span of the
    three coefficients, including the zero phase coefficient case. -/
theorem phase_kill (q : C22ProjectiveRoot) {C : Finset K} {t : K}
    (hC : C.card = 4) (ht : t ≠ 0) {A B D E : ℂ}
    (h : ∀ x ∈ C, A * chi x + B * chi (x-1) + D = E * phase q (t*x)) : E = 0 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let L : ↥C → ℚ := fun i => Fold.digit i.val
  let R : ↥C → ℚ := fun i => Fold.digit (i.val-1)
  let w : ↥C → K := fun i => t*i.val
  have hw : Function.Injective w := by
    exact fun _ _ he => Subtype.ext (mul_left_cancel₀ ht he)
  have hc : Fintype.card ↥C = 4 := (Fintype.card_coe C).trans hC
  obtain ⟨f,⟨j,hj⟩,hs,hl,hr⟩ := Fold.annihilate hc L R
  by_contra ne
  refine hj (Fold.injective_zero q w f hw hs ?_ j)
  apply mul_left_cancel₀ ne
  rw [mul_zero]
  calc
    _ = ∑ i, (A * algebraMap ℚ ℂ (f i * L i) +
        B * algebraMap ℚ ℂ (f i * R i) + D * algebraMap ℚ ℂ (f i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [w,L,R,map_mul,Fold.digit_complex]
      rw [mul_left_comm E,← h _ i.property]
      ring
    _ = 0 := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← map_sum,← map_sum,← map_sum,hl,hr,hs,map_zero]
      ring

end SingleSeven

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
