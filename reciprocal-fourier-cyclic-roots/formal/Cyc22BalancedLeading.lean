module

public import Cyc22BalancedOrders

/-!
# The first six unsigned moments and the first two signed moments
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {P : Panel} {h : Tab}

theorem zero_low (s : Lift P.cut h) {j m : ℕ} (hj : j+m ≤ 5) :
    mom h 1 j m = 0 := by
  have hc : j+m < P.C.card := by rw [P.nc]; omega
  have he := recover (j+m) hc (coeff h 1 (j+m)) (s.long_low (by omega)) j (by omega)
  rw [coeff, Nat.add_sub_cancel_left] at he
  exact (mul_eq_zero.mp he).resolve_left (fi_ne (by omega))

/-- Constancy, not vanishing, forces the leading coefficient to be zero
when the number of distinct points exceeds the degree. -/
theorem leading_zero {T : Finset F} {a : ℕ → F} {n : ℕ} (hn : n ≠ 0)
    (ht : n < T.card) (hc : ∀ d ∈ T, ∀ e ∈ T, poly a n d = poly a n e) :
    a n = 0 := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  let b := fun i : ℕ => a i - if i = 0 then poly a n e else 0
  have hb (t : F) : poly b n t = poly a n t - poly a n e := by
    simp [poly,b,mul_sub, Finset.sum_sub_distrib, mul_ite]
  have hz := recover n ht b (fun d hd => by rw [hb,hc d hd e he,sub_self]) n le_rfl
  simpa only [b,ite_eq_right hn,sub_zero] using hz

theorem signed_low (s : Lift P.cut h) {j : ℕ} (hj : j = 1 ∨ j = 2) :
    mom h P.cut.sign j 0 = 0 := by
  have hc : j < P.D.card := by rw [P.nd]; omega
  have he := leading_zero (a := coeff h P.cut.sign j) (by omega) hc (s.short_eq (by omega))
  rw [coeff, Nat.sub_self] at he
  exact (mul_eq_zero.mp he).resolve_left (fi_ne (by omega))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
