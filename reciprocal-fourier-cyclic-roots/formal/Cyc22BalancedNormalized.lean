module

import Cyc22DigitsLabelCentralFlatQuadUnwind
public import Cyc22BalancedRawPrice

/-!
# Factorials only at indices below eleven
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The inverse factorial is used only when the index is at most ten. -/
@[expose] noncomputable def fi (n : ℕ) : F := (n.factorial : F)⁻¹

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.QuadJets.Unwind
  renaming unit_fact → fact_ne

theorem fi_ne {n : ℕ} (h : n ≤ 10) : fi n ≠ 0 := inv_ne_zero (fact_ne h)

theorem fi_choose {n j : ℕ} (hn : n ≤ 10) (hj : j ≤ n) :
    fi n * (n.choose j : F) = fi j * fi (n-j) := by
  have e : (n.choose j : F) * (j.factorial : F) * ((n-j).factorial : F)
      = (n.factorial : F) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hj]
  unfold fi
  apply mul_right_cancel₀ (fact_ne hn)
  calc
    _ = (n.choose j : F) * ((n.factorial : F)⁻¹ * (n.factorial : F)) := by ring
    _ = (n.choose j : F) := by rw [inv_mul_cancel₀ (fact_ne hn), mul_one]
    _ = (n.choose j : F) *
        ((j.factorial : F)⁻¹ * (j.factorial : F)) *
        (((n-j).factorial : F)⁻¹ * ((n-j).factorial : F)) := by
      rw [inv_mul_cancel₀ (fact_ne (show j ≤ 10 by omega)),
        inv_mul_cancel₀ (fact_ne (show n-j ≤ 10 by omega)), mul_one, mul_one]
    _ = _ := by rw [← e]; ring

/-- Only the cyclic degree is divided out here. The remaining j! enters
the coefficient separately; the row recurrence therefore has no factorials. -/
@[expose] noncomputable def mom (h : Tab) (w : F → ℤ) (j m : ℕ) : F :=
  fi m * atom h w j m

/-- Factorially weighted mixed moment at the chosen index. -/
@[expose] noncomputable def coeff (h : Tab) (w : F → ℤ) (n j : ℕ) : F :=
  fi j * mom h w j (n-j)

theorem normalized (h : Tab) (w : F → ℤ) {n : ℕ} (hn : n ≤ 10) (d : F) :
    poly (coeff h w n) n d = fi n * price h w n d := by
  rw [price_raw, poly, poly, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have he := fi_choose hn (show j ≤ n by have := Finset.mem_range.mp hj; omega)
  rw [coeff,mom,raw,← mul_assoc _ _ (atom h w j (n-j)),← he]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
