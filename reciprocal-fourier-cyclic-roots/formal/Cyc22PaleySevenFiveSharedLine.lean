module

public import Cyc22PaleySevenFiveTwoWindows

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

variable {q : C22ProjectiveRoot} {g h : F} {R : Keys} {L : Line q g R}

/-- Coefficient of the positive wave evaluated at the pivot site. -/
abbrev pivot (L : Line q g R) (h : F) := L.b * chi q g h
/-- Negative major value divided by the pivot amplitude. -/
abbrev signalAt (L : Line q g R) (h t : F) := -L.high t / pivot L h

theorem Shared.nonzero (s : Shared L h) : pivot L h ≠ 0 := by
  intro hx
  have hz : pivot L h + L.c * chi q g (-h) = 0 := s.low
  rw [hx,zero_add] at hz
  rcases L.live with hb | hc
  · exact hb ((mul_eq_zero.mp hx).resolve_right (chi_unit _ _ _))
  exact hc ((mul_eq_zero.mp hz).resolve_right (chi_unit _ _ _))

theorem Shared.minority (s : Shared L h) (t : F) :
    L.low t = pivot L h * skew (chi q g) h t := by
  have ha : chi q g h * chi q g (t-h) = chi q g t := by
    rw [← chi_add,show h+(t-h) = t by ring]
  have hb : chi q g (-h) * chi q g (-(t-h)) = chi q g (-t) := by
    rw [← chi_add,show -h + -(t-h) = -t by ring]
  have hc := s.low
  dsimp only [Line.low,pair,pivot,skew] at hc ⊢
  linear_combination chi q g (-(t-h)) * hc - L.b * ha - L.c * hb

theorem Shared.plus (s : Shared L h) {t : F} (ht : L.high t + L.low t = 0) :
    signalAt L h t = skew (chi q g) h t := by
  rw [signalAt,div_eq_iff s.nonzero,mul_comm,← s.minority]
  linear_combination -ht

theorem Shared.minus (s : Shared L h) {t : F} (ht : L.high t - L.low t = 0) :
    signalAt L h t = -skew (chi q g) h t := by
  rw [signalAt,div_eq_iff s.nonzero,mul_comm,mul_neg,← s.minority,sub_eq_zero.mp ht]

theorem Shared.off (s : Shared L h) : signalAt L h h = 0 := by
  rw [signalAt,s.high,neg_zero,zero_div]

theorem shifted_run (hr : R.card = 5) (L : Line q g R) (h t : F) :
    recur5 (board q g R) (signalAt L h t) (signalAt L h (t+1)) (signalAt L h (t+2))
      (signalAt L h (t+3)) (signalAt L h (t+4)) (signalAt L h (t+5)) = 0 := by
  have e := run_at hr L t
  simp only [signalAt,recur5,div_eq_mul_inv] at e ⊢
  linear_combination -(pivot L h)⁻¹ * e

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
