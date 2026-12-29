module

public import Cyc22TwelveRawPaley

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

/-- This is not a ring homomorphism. Only the three colours 0 and ±1 are transported. -/
@[expose] def up (x : K) : ℂ := if x = 1 then 1 else if x = -1 then -1 else 0
/-- Complex lift of the quadratic character modulo eleven. -/
@[expose] def chi (x : K) : ℂ := up (x^5)

theorem up_one : up 1 = 1 := ite_eq_left rfl
theorem up_neg_one : up (-1) = -1 := by
  unfold up
  rw [ite_eq_right (by decide : (-1 : K) ≠ 1), ite_eq_left rfl]

theorem up_zero : up 0 = 0 := by
  unfold up
  rw [ite_eq_right (by decide : (0 : K) ≠ 1),ite_eq_right (by decide : (0 : K) ≠ -1)]

theorem up_times {x y : K} (hx : Gap.pm x) (hy : Gap.pm y) :
    up (x*y) = up x * up y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp [up_one,up_neg_one]

theorem fifth {x : K} (hx : x ≠ 0) : Gap.pm (x^5) := by
  have h := Gap.eta_pm hx
  rwa [Gap.eta_at, sub_zero] at h

theorem chi_zero : chi 0 = 0 := by simp [chi,up_zero]
theorem chi_one : chi 1 = 1 := by simp [chi,up_one]

theorem chi_sign {x : K} (hx : x ≠ 0) : chi x = 1 ∨ chi x = -1 := by
  rcases fifth hx with h | h
  · exact Or.inl ((congrArg up h).trans up_one)
  · exact Or.inr ((congrArg up h).trans up_neg_one)

theorem chi_times (x y : K) : chi (x*y) = chi x * chi y := by
  by_cases hx : x = 0
  · simp [hx,chi_zero]
  by_cases hy : y = 0
  · simp [hy,chi_zero]
  unfold chi
  rw [mul_pow, up_times (fifth hx) (fifth hy)]

theorem chi_minus (x : K) : chi (-x) = -chi x := by
  have h : chi (-1) = -1 := by
    rw [chi, show (-1:K)^5 = -1 by decide, up_neg_one]
  rw [← neg_one_mul x, chi_times,h,neg_one_mul]

namespace ColumnFrame
variable {V : Shore} (c : ColumnFrame V)

theorem bias_up (w y : K) : c.bias w y = up (keySign V (c.fromKey w y)) := by
  by_cases he : c.fromKey w y ∈ keys V 0
  · simp [he,bias,keySign,up_one]
  · simp [he,bias,keySign,up_neg_one]

theorem rescale {w : K} (hw : w ≠ 0) (y i : K) :
    chi (c.fromKey w y - i) = chi (w⁻¹) * chi (y - c.toKey w i) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [← chi_times]
  congr 1
  unfold fromKey toKey
  field_simp
  ring

end ColumnFrame

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
