module

public import Cyc22PaleyTripleNewton
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem root_product_zero {S : Keys} {x : F} (hx : x ∈ S) : rootProduct S x = 0 :=
  Finset.prod_eq_zero (f := fun i : F => x-i) hx (sub_self x)

variable {P N : Keys} {h k r : F}

theorem quartic_coefficients (g : TripleGap P N h k r) (s : TripleMoments P N h k r) :
    quarticA P = quarticA N ∧ quarticB P = quarticB N ∧ quarticC P = quarticC N := by
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < P.card by rw [g.pos]; decide)
  have he (x : F) (hx : x ∈ P) :
      (quarticA P-quarticA N)*x^3 + (quarticB P-quarticB N)*x^2 +
        (quarticC P-quarticC N)*x + (quarticD P-quarticD N) =
        -(24 * rootProduct N u) := by
    calc
      _ = 24 * rootProduct P x - 24 * rootProduct N x := by
        rw [cubic_remainder g.pos,cubic_remainder g.neg]
        ring
      _ = _ := by rw [root_product_zero hx,other_constant g s hx hu,mul_zero,zero_sub]
  obtain ⟨ha,hb,hc⟩ := constant_on_four g.pos he
  exact ⟨sub_eq_zero.mp ha,sub_eq_zero.mp hb,sub_eq_zero.mp hc⟩

theorem first_three_equal (g : TripleGap P N h k r) (s : TripleMoments P N h k r) :
    unsignedPower P 1 = unsignedPower N 1 ∧ unsignedPower P 2 = unsignedPower N 2 ∧
    unsignedPower P 3 = unsignedPower N 3 := by
  obtain ⟨ha,hb,hc⟩ := quartic_coefficients g s
  have h₁ := mul_left_cancel₀ (by decide : (-24 : F) ≠ 0)
    (show (-24)*unsignedPower P 1 = (-24)*unsignedPower N 1 from ha)
  rw [quarticB,quarticB,h₁] at hb
  have he := mul_left_cancel₀ (by decide : (12 : F) ≠ 0) hb
  rw [sub_eq_add_neg,sub_eq_add_neg] at he
  have h₂ : unsignedPower P 2 = unsignedPower N 2 := by
    simpa only [neg_neg] using congrArg (fun x : F => -x) (add_left_cancel he)
  rw [quarticC,quarticC,h₁,h₂] at hc
  have hf := mul_left_cancel₀ (by decide : (-4 : F) ≠ 0) hc
  exact ⟨h₁,h₂,mul_left_cancel₀ (by decide : (2 : F) ≠ 0) (add_left_cancel hf)⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
