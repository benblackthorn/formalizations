module

public import Cyc22BalancedDifferences
import Cyc22BalancedPrimitiveSeed
import Cyc22BalancedIntegralSeed
import Mathlib.FieldTheory.Finite.Basic

/-!
# Degree ten separates a nonzero entry of a primitive seed
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem point_ten (i y a : F) :
    (i-y)^10 * a = a - (if i = y then a else 0) := by
  by_cases he : i = y
  · simp [he]
  have h : (i-y)^10 = 1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr he)
    rw [← pow_succ, one_mul]
    simpa only [ZMod.card] using FiniteField.pow_card (i-y)
  rw [h, one_mul, ite_eq_right he, sub_zero]

/-- The seed itself need not have a nonzero modular mass. By its zero
integer means, the tenth centered moment is minus the designated entry. -/
theorem Seed.obtain_lift {c : Cut} {f : Tab} (h : Seed c f) {x y : F}
    (ha : (f x y : F) ≠ 0) : ∃ u : Tab, Lift c u := by
  by_contra no
  have he := seed_vanish no 10 h x y
  have hz : (∑ i, (f x i : F)) = 0 := by rw [← Int.cast_sum, h.mean, Int.cast_zero]
  simp [point_ten, Finset.sum_sub_distrib, hz] at he
  exact ha he

/-- Physical equations on the original q imply the existence of one
nontrivial mass table in the same two channels. -/
theorem Physical.lift {q : C22ProjectiveRoot} {c : Cut} {a : F → ℂ}
    (h : Physical q c a) : ∃ u : Tab, Lift c u := by
  obtain ⟨f,hf,x,i,hi⟩ := h.integer_seed
  obtain ⟨g,hg,y,j,hj⟩ := hf.primitive hi
  exact hg.obtain_lift hj

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
