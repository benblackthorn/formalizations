module

public import Cyc22BalancedCoordinate

/-!
# A nonzero integral seed of exact cyclic equations
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem cast_take (q : C22ProjectiveRoot) (a : F → ℂ)
    (l : ℂ →ₗ[ℚ] ℚ) {f : Tab} (he : ∀ x i, (f x i : ℚ) = l (capWave q (-i) * a x))
    (w : F → ℤ) (d i : F) :
    (takeAt w f d i : ℚ) = l (capWave q (-i) * readAt q w a d) := by
  rw [takeAt, readAt, Int.cast_sum, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Int.cast_mul, he, show -(i-d*x) = -i+d*x by ring, capWave_add]
  rw [show capWave q (-i) * ((w x : ℂ) * (capWave q (d*x) * a x)) =
      (w x : ℂ) * (capWave q (-i) * capWave q (d*x) * a x) by ring]
  rw [← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]

/-- Taken on the actual positive physical character, the index −i accounts
for the subtraction in the cyclic shifts. -/
theorem Physical.integer_seed {q : C22ProjectiveRoot} {c : Cut} {a : F → ℂ}
    (h : Physical q c a) : ∃ f : Tab, Seed c f ∧ ∃ x i, f x i ≠ 0 := by
  obtain ⟨y,hy⟩ := h.some
  let g (u : F × F) := capWave q (-u.2) * a u.1
  obtain ⟨l,u,hit,hl⟩ := coordinate g (y,0) (mul_ne_zero (capWave_ne q _) hy)
  let f : Tab := fun x i => u (x,i)
  have he (x i : F) : (f x i : ℚ) = l (capWave q (-i) * a x) := hl (x,i)
  refine ⟨f, ?_, y, 0, ?_⟩
  · constructor
    · intro x hx i
      have e : (f x i : ℚ) = 0 := by rw [he, h.support x hx, mul_zero, map_zero]
      exact_mod_cast e
    · intro x
      have hs : ∑ i : F, capWave q (-i) = 0 := by
        simpa only [mul_neg_one] using capWave_sum q (show (-1:F) ≠ 0 by decide)
      have e : ∑ i, (f x i : ℚ) = 0 := by
        simp only [he, ← map_sum, ← Finset.sum_mul, hs, zero_mul, map_zero]
      exact_mod_cast e
    · intro d hd i
      have e : (takeAt 1 f d i : ℚ) = 0 := by
        rw [cast_take q a l he, h.long d hd, mul_zero, map_zero]
      exact_mod_cast e
    · intro d hd e he' i
      have eq : (takeAt c.sign f d i : ℚ) = (takeAt c.sign f e i : ℚ) := by
        rw [cast_take q a l he, cast_take q a l he, h.short d hd e he']
      exact_mod_cast eq
  · have hn : (f y 0 : ℚ) ≠ 0 := by rw [he]; exact hit
    exact_mod_cast hn

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
