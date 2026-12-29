module

public import Cyc22DigitsLabelCentralFlatWeighted
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (Sides cover eval_range)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {C D : Keys} {a b : ℕ}

theorem hankel_tail (h : SignedTail C D a b)
    (hab : a+b = 11) (hba : b ≤ a)
    (hc : ((C ∪ D)ᶜ).card = (C ∩ D).card) (hd : (C ∩ D).card < b) :
    HankelCut C D (b-(C ∩ D).card) := by
  obtain ⟨R,hn,hr,ht⟩ := weighted_tail h hab hba hc hd
  refine ⟨R.coeff,⟨R.natDegree,?_,?_⟩,?_⟩
  · rw [Polynomial.degree_eq_natDegree hn] at hr
    exact WithBot.coe_lt_coe.mp hr
  · rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hn
  · intro i hi
    have hp : 0 < b-(C ∩ D).card := by omega
    refine Eq.trans ?_ (ht i hi)
    simp only [momentAt,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [eval_range hr hp,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring

/-- Applies to the actual mask at one q. No zero determinant in
the finite field is used to assert a complex dependency. -/
theorem central_hankel {q : C22ProjectiveRoot} {U V : Shore}
    (hu : U.card = 11) (hv : V.card = 11) (hc : Sides V C D)
    (hf : Fits (U,V)) (hr : (c22OrderedFourierMinor q U V).rank < U.card) :
    HankelCut C D (bandMinority U - doubles V) := by
  have h := signed_tail hu hv hc hf hr
  obtain ⟨ha,hb,_⟩ := split_numbers U
  obtain ⟨he,hk⟩ := cover hv hc
  have hl : 0 < loss q (sites (U,V)) := by
    rw [loss_sites]
    change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ)
    omega
  have hs := (positive_bounds (hu.trans hv.symm).le hf hl).2.1
  rw [← he]
  apply hankel_tail h (ha.trans hu) hb
  · rw [Finset.card_compl,ZMod.card]
    omega
  · omega

private theorem two_rows {u v x y z : F} (hn : u ≠ 0 ∨ v ≠ 0)
    (h₀ : u*x + v*y = 0) (h₁ : u*y + v*z = 0) : x*z = y^2 := by
  apply sub_eq_zero.mp
  rcases hn with hu|hv
  · apply mul_left_cancel₀ hu
    calc
      u * (x*z-y^2) = z * (u*x + v*y) - y * (u*y + v*z) := by ring
      _ = u * 0 := by simp only [h₀,h₁,mul_zero,sub_zero]
  · apply mul_left_cancel₀ hv
    calc
      v * (x*z-y^2) = x * (u*y + v*z) - y * (u*x + v*y) := by ring
      _ = v * 0 := by simp only [h₀,h₁,mul_zero,sub_zero]

theorem variance_zero (h : HankelCut C D 2) :
    momentAt C D 0 * momentAt C D 2 = (momentAt C D 1)^2 := by
  obtain ⟨c,⟨j,hj,hn⟩,he⟩ := h
  have hv : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact .inl hn
    · exact .inr hn
  apply two_rows hv
  · simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] using he 0 (by decide)
  · simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] using he 1 (by decide)

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
