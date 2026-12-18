module

public import ConductorDescent.Interval.DigitsDiagram

/-!
# Time and colour characters modulo a cyclotomic value

Evaluate at four modulo Φ₂₁(4). The argument only uses
the ring laws, the two character laws and orthogonality.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

/-- Ring for evaluating the characters of orders three and seven. -/
abbrev R := ZMod 12783421

/-- The fixed time character. -/
@[expose]
def tau (y : Nine.Three) : R := 4 ^ (7 * y.toAdd.val)

/-- Colour character of index j. -/
@[expose]
def chi (j c : Fin 7) : R := 4 ^ (3 * (j*c).val)

theorem tau_one : tau 1 = 1 := by decide +kernel

theorem tau_div (y z : Nine.Three) : tau ((y⁻¹*z)⁻¹) = tau y * tau z⁻¹ :=
  (by decide +kernel : ∀ y z, tau ((y⁻¹*z)⁻¹) = tau y * tau z⁻¹) y z

theorem chi_zero (j : Fin 7) : chi j 0 = 1 :=
  (by decide +kernel : ∀ j, chi j 0 = 1) j

theorem chi_add (j c d : Fin 7) : chi j (c+d) = chi j c * chi j d :=
  (by decide +kernel : ∀ j c d, chi j (c+d) = chi j c * chi j d) j c d

theorem chi_sub (j c d : Fin 7) : chi j (c-d) = chi j c * chi (-j) d :=
  (by decide +kernel : ∀ j c d, chi j (c-d) = chi j c * chi (-j) d) j c d

theorem chi_sum (j : Fin 7) (ne : j ≠ 0) : ∑ c, chi j c = 0 := by
  have h : ∀ j, j ≠ 0 → ∑ c, chi j c = 0 := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
    decide +kernel
  exact h j ne

theorem orthogonal (c d : Fin 7) :
    (∑ j, chi j c * chi (-j) d) = if c = d then 7 else 0 := by
  have h : ∀ c d, (∑ j, chi j c * chi (-j) d) = if c = d then 7 else 0 := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
    decide +kernel
  exact h c d

end ConductorDescent.Interval.Prism
