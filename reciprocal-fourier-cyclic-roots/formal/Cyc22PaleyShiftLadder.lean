module

public import Cyc22PaleyShiftMinors
public import Cyc22PaleyShiftChoices

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable {P N T : Keys} {t u v d : F}

theorem third_minor (h : ShiftOrders P N T d) (hd : d ≠ 0) (ht : t ∈ T)
    (hu : u ∈ T) (hv : v ∈ T) (hs : threeVD t u v ≠ 0)
    (hl : shiftedQuadratic t u v d ≠ 0)
    (hi : wordPower P N 3 * wordPower P N 3 = wordPower P N 2 * wordPower P N 4) :
    wordPower P N 1 * wordPower P N 5 = wordPower P N 2 * wordPower P N 4 := by
  have he := h t ht u hu v hv 6
  rw [paired_order_six,hi,add_assoc,← add_mul _ _ (wordPower P N 2 * wordPower P N 4),
    cross_six_outer,cross_six_inner] at he
  apply sub_eq_zero.mp
  apply mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide : (30 : F) ≠ 0) hd) hs) hl)
  rw [mul_zero]
  calc
    _ = -(6 * -(5*d*threeVD t u v*shiftedQuadratic t u v d) *
            (wordPower P N 1 * wordPower P N 5) +
          30*d*threeVD t u v*shiftedQuadratic t u v d *
            (wordPower P N 2 * wordPower P N 4)) := by ring
    _ = 0 := by rw [he,neg_zero]

theorem ladder_of_orders (h : ShiftOrders P N T d) (hd : d ≠ 0) (hc : T.card = 5) :
    PowerLadder P N := by
  obtain ⟨t,ht,u,hu,E,he,hv⟩ := three_left hc
  obtain ⟨v,h₁,h₂⟩ := shifted_linear_choice t u d he
  obtain ⟨w,h₃,h₄⟩ := shifted_quadratic_choice t u d he
  have ha := first_minor h hd ht hu (hv v h₁).1 (hv v h₁).2
  have hb := second_minor h hd ht hu (hv v h₁).1 (hv v h₁).2 h₂
  exact ⟨ha,hb,fun hn =>
    third_minor h hd ht hu (hv w h₃).1 (hv w h₃).2 h₄ (inner_product_eq hn ha hb)⟩

/-- At one primitive q, collinearity at five actual sites forces
the two centred words to be the two colours. -/
theorem shift_forces_colour {q : C22ProjectiveRoot} {a b c : ℂ}
    (hs : OneHole P N 0) (h : ShiftLine q P N T d a b c)
    (hb : b ≠ 0) (hd : d ≠ 0) (hc : T.card = 5) :
    ∃ k, P = colour k ∧ N = colour (!k) :=
  ladder_colour hs (ladder_of_orders (shift_orders h hb) hd hc)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
