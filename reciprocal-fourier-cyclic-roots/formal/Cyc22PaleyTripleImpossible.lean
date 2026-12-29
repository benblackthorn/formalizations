module

public import Cyc22PaleyTripleCompare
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

variable {P N : Keys} {h k r : F}

theorem fourth_equal (g : TripleGap P N h k r) (s : TripleMoments P N h k r) :
    unsignedPower P 4 = unsignedPower N 4 := by
  obtain ⟨h₁,h₂,h₃⟩ := first_three_equal g s
  have he := s 1 (by decide)
  rw [signSum,sub_eq_zero,gap_power_sum,gap_power_sum] at he
  change unsignedPower P 4 - (h+k+r)*unsignedPower P 3 +
      (h*k+h*r+k*r)*unsignedPower P 2 - h*k*r*unsignedPower P 1 =
    unsignedPower N 4 - (h+k+r)*unsignedPower N 3 +
      (h*k+h*r+k*r)*unsignedPower N 2 - h*k*r*unsignedPower N 1 at he
  rw [h₁,h₂,h₃] at he
  simp only [sub_eq_add_neg] at he
  exact add_right_cancel (add_right_cancel (add_right_cancel he))

/-- A single contradiction for both the overlapping-frequency and
reverse-parity branches. The weights may vanish only on the holes. -/
theorem no_triple_gap (g : TripleGap P N h k r) (s : TripleMoments P N h k r) : False := by
  obtain ⟨h₁,h₂,h₃⟩ := first_three_equal g s
  have h₄ := fourth_equal g s
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < P.card by rw [g.pos]; decide)
  have he := raw_newton g.pos x
  rw [h₁,h₂,h₃,h₄,raw_newton g.neg,root_product_zero hx,mul_zero] at he
  have hn : rootProduct N x ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro i hi hf
    exact Finset.disjoint_left.mp g.apart hx ((sub_eq_zero.mp hf).symm ▸ hi)
  exact (mul_ne_zero (by decide : (24 : F) ≠ 0) hn) he

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
