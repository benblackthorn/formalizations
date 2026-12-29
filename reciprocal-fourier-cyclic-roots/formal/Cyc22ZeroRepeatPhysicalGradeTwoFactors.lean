module

public import Cyc22ZeroRepeatPhysicalPairedVanishing

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Polynomial

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- The original short bracket, after taking the translation out of the two
actual long columns, has common center g plus δ times the omitted key.
The order of the two original y labels fixes the sign of h. -/
theorem translated_short_exponents
    (o Hsum s i j ell δ y : F) (hN : i+j = s-ell) :
    let g := 200 + o*Hsum - δ*s
    let h := y*(i-j)
    ((o*(Hsum+i+j) + (200-(o+δ+y)*i-(o+δ-y)*j) = g+δ*ell-h) ∧
     (o*(Hsum+i+j) + (200-(o+δ+y)*j-(o+δ-y)*i) = g+δ*ell+h)) := by
  have h' : i+j+ell = s := by rw [hN]; ring
  subst s
  dsimp
  constructor <;> ring

/-- Coefficients of the exact exponential-difference part at the original two
signed exponents. No division by h is used, so this is a genuine divisibility
and coefficient identity even before asserting nonzero. -/
theorem short_difference_first_three (u h : F) :
    let D := expPoly8 (u-h) - expPoly8 (u+h)
    D.coeff 0 = 0 ∧
      D.coeff 1 = -2*h ∧
      D.coeff 2 = (-2*h)*u ∧
      D.coeff 3 = (-2*h)*(u^2/2+h^2/6) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [expPoly8_coeff]
  · norm_num [coeff_sub, expPoly8_coeff, Nat.factorial]; ring
  · norm_num [coeff_sub, expPoly8_coeff, Nat.factorial]
    field_simp [show (2 : F) ≠ 0 by decide, show (6 : F) ≠ 0 by decide]
    ring
  · norm_num [coeff_sub, expPoly8_coeff, Nat.factorial]
    field_simp [show (2 : F) ≠ 0 by decide, show (6 : F) ≠ 0 by decide]
    ring

/-- Under actual total grade-0 and grade-1 vanishing, removing the common
degree-one and degree-two factors is sound after summing. -/
theorem remove_common_grade_two
    (g w₀ w₁ w₂ q₀ q₁ q₂ r₀ r₁ r₂ : F)
    (h0 : w₀+w₁+w₂ = 0) (h1 : w₀*q₀+w₁*q₁+w₂*q₂ = 0) :
    w₀*(r₀+g*q₀+g^2/2) + w₁*(r₁+g*q₁+g^2/2) + w₂*(r₂+g*q₂+g^2/2) =
      w₀*r₀+w₁*r₁+w₂*r₂ := by
  calc
    _ = (w₀*r₀+w₁*r₁+w₂*r₂) + g*(w₀*q₀+w₁*q₁+w₂*q₂)+g^2/2*(w₀+w₁+w₂) := by ring
    _ = _ := by rw [h0,h1]; ring

end RF.CyclicRootRoles.At22.ZeroRepeat
