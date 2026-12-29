module

public import Cyc22PaleyReverseTerms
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

variable {X Y D : Keys} {h k r t a b c : F}

theorem reverse_constant (he : ReverseOrders X Y D h k r t a b c)
    (hd : D.card = 3) (hl : reverseFactor h k r a b c ≠ 0) :
    signSum X Y (reverseBlock h k r 0) = 0 := by
  obtain ⟨d,ho⟩ := Finset.card_pos.mp (show 0 < D.card by rw [hd]; decide)
  have hx := he d ho 6
  rw [reverse_six,signSum_mul] at hx
  exact (mul_eq_zero.mp hx).resolve_left hl

theorem reverse_linear (he : ReverseOrders X Y D h k r t a b c)
    (hd : D.card = 3) (hl : reverseFactor h k r a b c ≠ 0) :
    signSum X Y (reverseBlock h k r 1) = 0 := by
  have hp := reverse_interpolate hd t 0
    (7 * reverseFactor h k r a b c * signSum X Y (reverseBlock h k r 1))
    (signSum X Y (reverseTail h k r a b c 7)) (by
      intro d ho
      have hx := he d ho 7
      rw [reverse_seven,signSum_add,signSum_mul,signSum_mul] at hx
      rw [mul_zero,zero_add]
      exact hx)
  exact (mul_eq_zero.mp hp.2.1).resolve_left (mul_ne_zero (by decide : (7 : F) ≠ 0) hl)

theorem reverse_quadratic (he : ReverseOrders X Y D h k r t a b c)
    (hd : D.card = 3) (hl : reverseFactor h k r a b c ≠ 0) :
    signSum X Y (reverseBlock h k r 2) = 0 := by
  have hp := reverse_interpolate hd t
    (28 * reverseFactor h k r a b c * signSum X Y (reverseBlock h k r 2))
    (signSum X Y (fun i => 8 * i * reverseTail h k r a b c 7 i))
    (signSum X Y (reverseTail h k r a b c 8)) (by
      intro d ho
      have hx := he d ho 8
      rw [reverse_eight,signSum_add,signSum_add,signSum_mul,signSum_mul,signSum_mul] at hx
      exact hx)
  exact (mul_eq_zero.mp hp.1).resolve_left (mul_ne_zero (by decide : (28 : F) ≠ 0) hl)

theorem reverse_moments (he : ReverseOrders X Y D h k r t a b c)
    (hd : D.card = 3) (hl : reverseFactor h k r a b c ≠ 0) : TripleMoments X Y h k r := by
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · exact reverse_constant he hd hl
  · exact reverse_linear he hd hl
  · exact reverse_quadratic he hd hl

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
