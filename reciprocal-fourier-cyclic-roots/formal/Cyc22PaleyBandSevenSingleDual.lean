module

public import Cyc22PaleyBandSevenSingleConvolve
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

open Polynomial IntegralJet

variable {K H N : Keys} {u : IntegralDual K} {b : F[X]} {v : ↥H → F[X]}

open SixField

/-- Dual moment divided by the integral normalization. -/
@[expose] def slot (u : IntegralDual K) (r n : ℕ) := moment u r n / (u.D:F)

theorem slot_low {r n : ℕ} (hr : r < K.card) (hn : n < K.card) :
    slot u r n = if r = n then 1 else 0 := by
  rw [slot,moment_low u hr hn]
  by_cases he : r = n
  · rw [ite_eq_left he,ite_eq_left he,div_self u.unit]
  · rw [ite_eq_right he,ite_eq_right he,zero_div]

theorem slot_steps (p : Five) (u : IntegralDual p.keys) (r n : ℕ) :
    slot u r (n+5) = p.sym1 id * slot u r (n+4) - p.sym2 id * slot u r (n+3) +
      p.sym3 id * slot u r (n+2) - p.sym4 id * slot u r (n+1) +
      p.sym5 id * slot u r n := by
  have hs : moment u r (n+5) =
      p.sym1 id * moment u r (n+4) - p.sym2 id * moment u r (n+3) +
      p.sym3 id * moment u r (n+2) - p.sym4 id * moment u r (n+1) +
      p.sym5 id * moment u r n := by
    simp only [moment,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hm := (p.field_zero t).mpr ht
    unfold Five.via at hm
    simp only [pow_add]
    linear_combination (u.mu r t : F)*t^n*hm
  simp only [slot,hs,add_div,sub_div,mul_div_assoc]

theorem first_high (p : Five) (u : IntegralDual p.keys) (hc : p.keys.card = 5) :
    slot u 4 5 = p.sym1 id ∧ slot u 2 5 = p.sym3 id := by
  have h (r : ℕ) (hr : r < 5) (n : ℕ) (hn : n < 5) :
      slot u r n = if r = n then 1 else 0 :=
    slot_low (by rw [hc]; exact hr) (by rw [hc]; exact hn)
  constructor
  · rw [show 5 = 0+5 from rfl,slot_steps]
    simp +decide [h]
  · rw [show 5 = 0+5 from rfl,slot_steps]
    simp +decide [h]

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
