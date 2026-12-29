module

public import Cyc22BalancedTripleCubic

/-!
# Why the two triple fibers have the same center and linear coefficient
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem common_cubic {P : Panel} {h : Tab} (s : Lift P.cut h)
    (p : Cubic P.X) (q : Cubic P.Y) : p.r = q.r ∧ p.a = q.a := by
  obtain ⟨x₁,y₁⟩ := low_pair s (.inl rfl)
  obtain ⟨x₂,y₂⟩ := low_pair s (.inr rfl)
  obtain ⟨he,hn⟩ := third_pair s
  obtain ⟨x₄,x₅⟩ := p.two_steps _ x₁ x₂
  obtain ⟨y₄,y₅⟩ := q.two_steps _ y₁ y₂
  have f₄ := (total_split s (by decide : (4:ℕ) ≠ 0)).symm.trans (zero_low s (by decide))
  have f₅ := (total_split s (by decide : (5:ℕ) ≠ 0)).symm.trans (zero_low s (by decide))
  rw [x₄,y₄,he] at f₄
  rw [x₅,y₅,he] at f₅
  have hr : p.r = q.r := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (show (3:F) ≠ 0 by decide)
    apply mul_right_cancel₀ hn
    calc
      _ = 3*p.r*rowSum P.X (amp h 0) 3 + 3*q.r*(-rowSum P.X (amp h 0) 3) := by ring
      _ = _ := by rw [f₄,mul_zero,zero_mul]
  refine ⟨hr,?_⟩
  apply Eq.symm
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ hn
  calc
    _ = (6*p.r^2-p.a)*rowSum P.X (amp h 0) 3 +
        (6*q.r^2-q.a)*(-rowSum P.X (amp h 0) 3) := by rw [hr]; ring
    _ = _ := by rw [f₅,zero_mul]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
