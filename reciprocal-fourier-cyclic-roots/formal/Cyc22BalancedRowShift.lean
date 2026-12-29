module

public import Cyc22BalancedScale

/-!
# The signed cubic and seven-site polynomial on the original common pivot
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open SevenOne.Balanced

variable {P : Panel} {h : Tab} {r : F}

private theorem across (o : Opposite P r) {x : F} (hx : x ∈ P.cut.S) (hn : x ≠ 0) :
    (x-r)^3+(x-r) = 2*(P.cut.sign x : F) ∧ (P.cut.sign x : F)^2 = 1 := by
  have he : x ∈ P.X ∪ P.Y := (Finset.mem_insert.mp hx).resolve_left hn
  rcases Finset.mem_union.mp he with h | h
  · have hv := scaled_root r 1 x (by rw [← o.even]; exact h)
    have hs : P.cut.sign x = 1 := by simp only [Panel.cut,ite_eq_left h]
    rw [hs,Int.cast_one]
    constructor
    · simpa using hv
    · exact one_pow _
  · have hv := scaled_root r (-1) x (by rw [← o.odd]; exact h)
    have h0 : x ∉ P.X := fun hz => Finset.disjoint_left.mp P.sep hz h
    have hs : P.cut.sign x = -1 := by simp only [Panel.cut,ite_eq_right h0,ite_eq_left h]
    rw [hs,Int.cast_neg,Int.cast_one]
    constructor
    · rw [show (-1:F)^2 = 1 by decide,one_mul,
        show (-1:F)^3 = -1 by decide] at hv
      exact hv
    · decide

theorem signed_shift (s : Lift P.cut h) (o : Opposite P r) (j m : ℕ) :
    J P h (j+1) m =
      H h (j+4) m - 3*r*H h (j+3) m + (3*r^2+1)*H h (j+2) m -
        (r^3+r)*H h (j+1) m := by
  simp only [J,H,s.unsigned,s.restrict P.cut.sign,rowSum,Finset.mul_sum]
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  have e : x*(2*(P.cut.sign x : F)) = x*((x-r)^3+(x-r)) := by
    by_cases hn : x = 0
    · rw [hn,zero_mul,zero_mul]
    rw [(across o hx hn).1]
  calc
    _ = (rowSum P.cut.S (amp h 0) 6)⁻¹*x^j*amp h m x*(x*(2*(P.cut.sign x : F))) := by
      unfold rowSum; ring
    _ = _ := by unfold rowSum; rw [e]; ring

/-- The seventh relation is multiplied by x so the shared slot needs no
assigned row sign. No division by x is used at that slot. -/
theorem seven_shift (s : Lift P.cut h) (o : Opposite P r) (j m : ℕ) :
    H h (j+7) m =
      6*r*H h (j+6) m - (15*r^2+2)*H h (j+5) m + (20*r^3+8*r)*H h (j+4) m -
      (15*r^4+12*r^2+1)*H h (j+3) m + (6*r^5+8*r^3+2*r)*H h (j+2) m +
      (4-(r^3+r)^2)*H h (j+1) m := by
  simp only [H,s.unsigned,rowSum,Finset.mul_sum]
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  have e : x*(((x-r)^3+(x-r))^2-4) = 0 := by
    by_cases hn : x = 0
    · rw [hn,zero_mul]
    obtain ⟨h₁,h₂⟩ := across o hx hn
    rw [h₁,mul_pow,h₂,mul_one,show (2:F)^2 = 4 by decide,sub_self,mul_zero]
  apply sub_eq_zero.mp
  calc
    _ = (rowSum P.cut.S (amp h 0) 6)⁻¹*x^j*amp h m x*(x*(((x-r)^3+(x-r))^2-4)) := by
      unfold rowSum; ring
    _ = _ := by rw [e,mul_zero]

theorem H7 (s : Lift P.cut h) (o : Opposite P r) : H h 7 0 = 6*r := by
  have e := seven_shift s o 0 0
  change H h 7 0 = 6*r*H h 6 0 - (15*r^2+2)*H h 5 0 + (20*r^3+8*r)*H h 4 0 -
    (15*r^4+12*r^2+1)*H h 3 0 + (6*r^5+8*r^3+2*r)*H h 2 0 +
    (4-(r^3+r)^2)*H h 1 0 at e
  rw [e,H6 s, Hlow (j := 5) (m := 0) s (by decide), Hlow (j := 4) (m := 0) s (by decide),
    Hlow (j := 3) (m := 0) s (by decide), Hlow (j := 2) (m := 0) s (by decide),
    Hlow (j := 1) (m := 0) s (by decide)]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
