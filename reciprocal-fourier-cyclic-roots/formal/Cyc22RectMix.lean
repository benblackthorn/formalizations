module

public import Cyc22RectSurvey

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {X Y M N : Finset Key} {u v : Key → ℂ} {q : ℂ}

/-- Integer-weighted evaluation of the packet coefficients. -/
noncomputable def watch (q : ℂ) (w : Coeff) (X : Finset Key) (u : Key → ℂ) :=
  ∑ z : Key, (w z : ℂ) * packet q X u z

theorem mixed_probe (q : ℂ) (w : Coeff) (X : Finset Key) (u : Key → ℂ) (i : ℕ) :
    (∑ x ∈ X, u x * probe q w i x) = watch q w X u / (slope q)^i := by
  simp only [probe,ev_weigh,ev_point,div_eq_mul_inv]
  calc
    _ = (∑ x ∈ X, ∑ z : Key, (w z : ℂ)*(u x*W q (x*z))) * ((slope q)^i)⁻¹ := by
      conv => rhs; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [← mul_assoc,Finset.mul_sum]
      apply congrArg (fun a => a * ((slope q)^i)⁻¹)
      apply Finset.sum_congr rfl
      intro z _
      rw [mul_comm z x]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [watch,packet,Finset.mul_sum]

theorem long_watch (law : ThreeLaw q X Y M N u v) {w : Coeff} {n : ℕ} (ok : Survey M n w) :
    watch q w X u = -watch q w Y v := by
  unfold watch
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z ∈ M
  · rw [law.first hz,mul_neg]
  · rw [ok.off z hz,Int.cast_zero,zero_mul,zero_mul,neg_zero]

theorem short_watch (law : ThreeLaw q X Y M N u v) {w : Coeff} {n : ℕ} (ok : Survey N n w) :
    watch q w X u = watch q w Y v := by
  unfold watch
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z ∈ N
  · rw [law.second hz]
  · rw [ok.off z hz,Int.cast_zero,zero_mul,zero_mul]

/-- Coefficient selected from one of two functions by a Boolean label. -/
@[expose] noncomputable def coeffs (u v : Key → ℂ) (t : Tag) := if t.1 then v t.2 else u t.2

end Cyc22.Rect
