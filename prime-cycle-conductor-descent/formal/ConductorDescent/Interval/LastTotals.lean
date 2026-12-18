module

public import ConductorDescent.Interval.LastHalf

/-!
# Totals at a prescribed seventh-root ratio

Sum first over the denominator sites. Right translation
visits every destination once. Substituting the signed
population formula leaves two special row counts, at
the reciprocal ratio and the frequent label divided by
the ratio.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
variable {q r s : ℕ} {d z : ℂ}

/-- All nonidentity right lags. -/
@[expose]
noncomputable def off (G : Type u) [Group G] [Fintype G] : Finset G := univ.erase 1

theorem off_card (G : Type u) [Group G] [Fintype G] :
    (off G).card = Fintype.card G - 1 := by
  rw [off, card_erase_of_mem (mem_univ _), card_univ]

theorem off_ne {t : G} (ht : t ∈ off G) : t ≠ 1 := (mem_erase.mp ht).1

private theorem across (row : IsRow 1001 A) (z : ℂ) :
    ∑ t, powerCount 143 z (products t A) =
      ∑ y, powerCount 143 (z * A y ^ 143) (rowBag A) := by
  simp only [products, powerCount_row, power_eq row]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact Equiv.sum_comp (Equiv.mulLeft x) (fun y => if A x ^ 143 = z * A y ^ 143 then 1 else 0)

omit [Group G] in
private theorem weighted (A : G → ℂ) (nz : z ≠ 0) (b : ℂ) (j : ℕ) :
    (∑ y, if z * A y ^ 143 = b then j else 0) =
      j * powerCount 143 (b / z) (rowBag A) := by
  rw [powerCount_row, mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [mul_ite, mul_one, mul_zero, eq_div_iff nz, mul_comm z]

theorem diagonal (row : IsRow 1001 A) (z : ℂ) :
    powerCount 143 z (products 1 A) = if z = 1 then Fintype.card G else 0 := by
  rw [products, powerCount_row]
  have eq (x : G) : (A x * star (A (x * 1))) ^ 143 = 1 :=
    (power_eq_one row 1 x).mpr (by rw [mul_one])
  simp only [eq]
  by_cases h : z = 1
  · simp [h]
  simp [h, Ne.symm h]

theorem Profile.total (h : Profile A d q r s) (hz : IsLetter 7 z) :
    (∑ t ∈ off G, powerCount 143 z (products t A)) +
      (if z = 1 then Fintype.card G else 0) + r * powerCount 143 (1 / z) (rowBag A) =
    Fintype.card G * 2 + q * powerCount 143 (d / z) (rowBag A) +
      s * powerCount 143 (1 / z) (rowBag A) := by
  have eq (y : G) : IsLetter 7 (z * A y ^ 143) := by
    change (z * A y ^ 143) ^ 7 = 1
    rw [mul_pow, show z ^ 7 = 1 from hz, one_mul]
    exact projected (h.row y)
  have sum := sum_congr (s₁ := univ) rfl (fun y _ => h.value _ (eq y))
  have nz := letter_ne_zero (by decide) hz
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_univ,
    smul_eq_mul, weighted A nz, weighted A nz, weighted A nz, ← across h.row,
    ← sum_erase_add _ _ (mem_univ 1), diagonal h.row] at sum
  exact sum

end ConductorDescent.Interval.Last
