module

public import ConductorDescent.Interval.SpectrumTransfer
import ConductorDescent.Interval.Parameters
import ConductorDescent.Boundary.Roots

/-!
# Recovering the coloured slices

A geometric sum singles out one letter in the first alphabet.
The weighted power sums vanish for exponents 1 through p − 1,
so each letter has the same total weight.
-/

public section

namespace ConductorDescent.Interval.Spectrum

universe u

open Boundary Finset
open scoped Classical

variable {p ℓ : ℕ} {I : Type u} [Fintype I] {w z : I → ℂ}

/-- If every nonconstant power sum vanishes, each slice has the mean weight. -/
theorem mean (hp : 0 < p) (hw : IsRow p w) (f : I → ℂ)
    (van : ∀ e ∈ range p, 0 < e → ∑ i, f i * w i ^ e = 0)
    {a : ℂ} (ha : a ∈ roots p) :
    (∑ i, if w i = a then f i else 0) * p = ∑ i, f i := by
  have power (e) (he : e ∈ range p) (hne : e ≠ 0) :
      ∑ i, f i * (w i / a) ^ e = 0 := by
    simp only [div_eq_mul_inv, mul_pow, ← mul_assoc, ← sum_mul,
      van e he (Nat.pos_of_ne_zero hne), zero_mul]
  have total : ∑ e ∈ range p, ∑ i, f i * (w i / a) ^ e = ∑ i, f i := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hp) power]
    simp
  rw [sum_comm] at total
  rw [sum_mul, ← total]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, letter_sum (root_div (hw i) ha)]
  simp only [div_eq_one_iff_eq (letter_ne_zero hp.ne' ha)]
  split <;> simp

theorem slice (pp : p.Prime) (hl : 0 < ℓ) (cop : p.Coprime ℓ)
    (hw : IsRow p w) (hz : IsRow ℓ z) (c : I → ℤ)
    (zero : ∑ i, (c i : ℂ) * (w i * z i) = 0)
    {a b : ℂ} (ha : a ∈ roots p) (hb : b ∈ roots p) :
    (∑ i, if w i = a then (c i : ℂ) * z i else 0) =
      ∑ i, if w i = b then (c i : ℂ) * z i else 0 := by
  have van (e) (he : e ∈ range p) (pos : 0 < e) :
      ∑ i, (c i : ℂ) * z i * w i ^ e = 0 := by
    simpa only [mul_assoc, mul_comm (z _) (_ ^ _)] using
      power_first pp hl cop hw hz c zero pos (mem_range.mp he)
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr pp.ne_zero)
    ((mean pp.pos hw _ van ha).trans (mean pp.pos hw _ van hb).symm)

end ConductorDescent.Interval.Spectrum
