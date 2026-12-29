module

public import Cyc22TwelveGapPower

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace Gap
open Polynomial

theorem square_zero {x : K} (h : x^2 = 0) : x = 0 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [pow_two] at h
  exact (mul_eq_zero.mp h).elim id id

/-- Ordering is (∞,a,b,c), with a→b→c. The bend B is η(c−a).
    The two sign pairs are (∞,b) and (a,c). -/
theorem scalar_block (w r s t B P : K) (hB : pm B) (hP : pm P)
    (hn : w^2 + r^2 + s^2 + t^2 = 3)
    (h0 : (r+s+t)^2 = 2*(1-P))
    (h1 : (-w-s-B*t)^2 = 2*(1-(-B)*P))
    (h2 : (-w+r-t)^2 = 2*(1-P))
    (h3 : (-w+B*r+s)^2 = 2*(1-(-B)*P)) : False := by
  rcases hB with rfl | rfl
  · have hne : (3:K) ≠ 3*(4+4) := by decide
    rcases hP with rfl | rfl
    · have z0 := square_zero (h0.trans (by decide : (2:K)*(1-1) = 0))
      have z2 := square_zero (h2.trans (by decide : (2:K)*(1-1) = 0))
      have hs : s = -r-t := calc
        _ = (r+s+t)-r-t := by ring
        _ = _ := by rw [z0,zero_sub]
      have hw : w = r-t := calc
        _ = (r-t)-(-w+r-t) := by ring
        _ = _ := by rw [z2,sub_zero]
      apply hne
      calc
        (3:K) = w^2+r^2+s^2+t^2 := hn.symm
        _ = 3*((-w-s-1*t)^2+(-w+1*r+s)^2) := by rw [hs,hw]; ring
        _ = _ := by rw [h1,h3]; decide
    · have z1 := square_zero (h1.trans (by decide : (2:K)*(1-(-1)*(-1)) = 0))
      have z3 := square_zero (h3.trans (by decide : (2:K)*(1-(-1)*(-1)) = 0))
      have hw : w = -s-t := calc
        _ = (-s-t)-(-w-s-1*t) := by ring
        _ = _ := by rw [z1,sub_zero]
      have hr : r = w-s := calc
        _ = (w-s)+(-w+1*r+s) := by ring
        _ = _ := by rw [z3,add_zero]
      apply hne
      calc
        (3:K) = w^2+r^2+s^2+t^2 := hn.symm
        _ = 3*((r+s+t)^2+(-w+r-t)^2) := by rw [hr,hw]; ring
        _ = _ := by rw [h0,h2]; decide
  · have hne : (3:K)*3 ≠
        2*(1-P)+2*(1-(-(-1))*P)+2*(1-P)+2*(1-(-(-1))*P) := by
      rcases hP with rfl | rfl <;> decide
    apply hne
    calc
      (3:K)*3 = 3*(w^2+r^2+s^2+t^2) := by rw [hn]
      _ = (r+s+t)^2+(-w-s-(-1)*t)^2+(-w+r-t)^2+(-w+(-1)*r+s)^2 := by ring
      _ = _ := by rw [h0,h1,h2,h3]

end Gap

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
