module

public import Cyc22RestReads

/-! Remove the eight roots symbolically, including both shared squares. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet
open Polynomial

attribute [local instance] primeFact

/-- Product of a quadratic factor and the difference of squares of the cubic and five. -/
@[expose] def vanish (A t : F) : F := (t^2-A)*((t^3+4*t)^2-25)

theorem zero_vanish {a b A t : F} (ha : a^2 = A) (hb : b^2 = A)
    (ht : t ∈ stars a b) : vanish A t = 0 := by
  change (t^2-A)*((hill t)^2-25) = 0
  simp only [stars,bright,shadow,Finset.mem_union,Finset.mem_insert] at ht
  rcases ht with (rfl | rfl | he) | (rfl | rfl | he)
  · rw [ha,sub_self,zero_mul]
  · rw [hb,sub_self,zero_mul]
  · rw [hill_root.mpr he]
    ring
  · rw [ha,sub_self,zero_mul]
  · rw [hb,sub_self,zero_mul]
  · have hm : hill t = -5 := by
      rw [← hill_root.mpr ((anti_iff t).mp he),hill_minus,neg_neg]
    rw [hm]
    ring

theorem avoid_square {t : F} (hn : t ≠ 0) (ht : t ∉ pole ∪ anti) :
    t^2 = 3 ∨ t^2 = 5 := by
  have hH : (hill t)^2-25 ≠ 0 := by
    intro he
    have hh : (hill t-5)*(hill t+5) = 0 := by
      calc
        _ = (hill t)^2-25 := by ring
        _ = 0 := he
    rcases mul_eq_zero.mp hh with h | h
    · exact ht (Finset.mem_union_left _ (hill_root.mp (sub_eq_zero.mp h)))
    · have hm : hill (-t) = 5 := by rw [hill_minus,add_eq_zero_iff_eq_neg.mp h,neg_neg]
      exact ht (Finset.mem_union_right _ ((anti_iff _).mpr (hill_root.mp hm)))
  have he : (t*((hill t)^2-25))*((t^2-3)*(t^2-5)) = 0 := by
    calc
      _ = (t^11-t)-11*(3*t^7+3*t^5-40*t^3+34*t) := by unfold hill; ring
      _ = 0 := by
        have ht' : t^11 = t := ZMod.pow_card t
        rw [ht',sub_self,show (11:F) = 0 by decide,zero_mul,sub_zero]
  simpa only [mul_eq_zero,sub_eq_zero] using
    (mul_eq_zero.mp he).resolve_left (mul_ne_zero hn hH)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
