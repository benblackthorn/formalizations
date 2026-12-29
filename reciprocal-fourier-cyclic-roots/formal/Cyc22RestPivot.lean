module

public import Cyc22RestWide

/-! The pivot is a unit after division, including both degree-zero columns. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet
open Polynomial

attribute [local instance] primeFact

variable {U V : Keys} {a b : F}

theorem head_board (u : IntegralDual U) (v : IntegralDual V)
    (hu : U.card = 6) (hv : V.card = 3) (s : Shot a b) (w : Fin 8 → F) :
    (∑ i, atInt (0 : F) ((board u v a b).body s i) * w i) =
    wide (rescaled u v w) s.site +
      (-5*(s.side : F)) * narrow (rescaled u v w) s.site := by
  rw [oct_sum]
  simp only [board, oct, Fin.coe_ofNat_eq_mod, Nat.reduceMod, wide, narrow,
    rescaled, map_mul, atInt_C, Int.cast_neg, Int.cast_ofNat]
  rw [head_at u (show 0 < U.card by omega), head_at u (show 1 < U.card by omega),
    head_at u (show 2 < U.card by omega), head_at u (show 3 < U.card by omega),
    head_at u (show 4 < U.card by omega), head_at u (show 5 < U.card by omega),
    head_at v (show 0 < V.card by omega), head_at v (show 1 < V.card by omega)]
  ring

theorem recover_vector (u : IntegralDual U) (v : IntegralDual V)
    (w : Fin 8 → F) (h : ∀ i, rescaled u v w i = 0) : ∀ i, w i = 0 := by
  intro i
  fin_cases i
  · exact (mul_eq_zero.mp (show scale u 0*w 0 = 0 from h 0)).resolve_left
      (scale_live u (by decide))
  · exact (mul_eq_zero.mp (show scale u 1*w 1 = 0 from h 1)).resolve_left
      (scale_live u (by decide))
  · exact (mul_eq_zero.mp (show scale u 2*w 2 = 0 from h 2)).resolve_left
      (scale_live u (by decide))
  · exact (mul_eq_zero.mp (show scale u 3*w 3 = 0 from h 3)).resolve_left
      (scale_live u (by decide))
  · exact (mul_eq_zero.mp (show scale u 4*w 4 = 0 from h 4)).resolve_left
      (scale_live u (by decide))
  · exact (mul_eq_zero.mp (show scale u 5*w 5 = 0 from h 5)).resolve_left
      (scale_live u (by decide))
  · exact (mul_eq_zero.mp (show scale v 0*w 6 = 0 from h 6)).resolve_left
      (scale_live v (by decide))
  · exact (mul_eq_zero.mp (show scale v 1*w 7 = 0 from h 7)).resolve_left
      (scale_live v (by decide))

theorem physical_pivot (u : IntegralDual U) (v : IntegralDual V)
    (hu : U.card = 6) (hv : V.card = 3) (hg : Good a b) :
    (board u v a b).solitary (select8 a b) := by
  intro w h
  apply recover_vector u v w
  apply wide_zero hg
  intro i
  rw [← head_board u v hu hv (select8 a b i) w]
  exact h i

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
