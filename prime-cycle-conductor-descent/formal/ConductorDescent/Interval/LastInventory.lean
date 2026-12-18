module

public import ConductorDescent.Interval.LastTotals
import ConductorDescent.Interval.LastDomination

/-!
# Agreements and ordinary ratios

There are three possible signed profiles. At order
twenty-six a ratio avoiding the exceptional labels in
either direction always occurs seventy-six times
over all nonidentity lags in a single row.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
variable {q r s i j k : ℕ} {d e z : ℂ}

theorem Profile.agreements (h : Profile A d q r s) :
    (Fintype.card G = 24 → (∑ t ∈ off G, powerCount 143 1 (products t A)) ≤ 166) ∧
    (Fintype.card G = 26 →
      172 ≤ (∑ t ∈ off G, powerCount 143 1 (products t A)) ∧
        (∑ t ∈ off G, powerCount 143 1 (products t A)) ≤ 220) := by
  have one : IsLetter 7 1 := one_pow _
  have sum := h.total one
  have main := h.value d h.valid
  have base := h.value 1 one
  rw [ite_eq_left (rfl : (1 : ℂ) = 1), div_one, div_one] at sum
  rcases h.cases with ⟨n, rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩
  all_goals
    by_cases same : d = 1
    · subst d
      simp only [ite_true, zero_mul, one_mul, add_zero] at *
      omega
    simp only [same, Ne.symm same, ite_true, ite_false, zero_mul, one_mul, add_zero] at *
    omega

private theorem quotient (a : IsLetter 7 d) (b : IsLetter 7 z) : IsLetter 7 (d / z) := by
  change (d / z) ^ 7 = 1
  rw [div_pow, show d ^ 7 = 1 from a, show z ^ 7 = 1 from b, div_one]

theorem Profile.ordinary (h : Profile A d q r s) (n : Fintype.card G = 26)
    (hz : IsLetter 7 z) (ne : z ≠ 1) (left : z ≠ d) (right : z ≠ d⁻¹) :
    (∑ t ∈ off G, powerCount 143 z (products t A)) = 76 := by
  have nz := letter_ne_zero (by decide) hz
  have src := h.value _ (quotient h.valid hz)
  have dst := h.value _ (quotient (show IsLetter 7 1 from one_pow _) hz)
  have sum := h.total hz
  have a : d / z ≠ 1 := mt (div_eq_one_iff_eq nz).mp (Ne.symm left)
  have b : 1 / z ≠ 1 := mt (div_eq_one_iff_eq nz).mp (Ne.symm ne)
  have c : 1 / z ≠ d := by
    rw [one_div]
    exact fun e => right (by rw [← e, inv_inv])
  have f := div_ne nz ne (letter_ne_zero (by decide) h.valid)
  simp only [a, b, c, f, ne, ite_false, add_zero] at src dst sum
  rw [src, dst] at sum
  have := h.cases
  omega

end ConductorDescent.Interval.Last
