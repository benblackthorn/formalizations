module

public import ConductorDescent.SmallNorm.TernaryGrid
import ConductorDescent.Interval.Realization

/-!
# Reading the table from product counts

Choose a representative q of an exterior coset. The table with
entries at q times the fifth and third roots has no marks.
Its size counts products with fifteenth power equal to that of q.
The first column counts those with the same fifth power as q.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary ConductorDescent.Interval Ten.Fibre Finset

universe u

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {q z w : ℂ} {t : G}

/-- Indicator that a product and the reference phase have equal nth powers. -/
@[expose]
noncomputable def hit (n : ℕ) (q x : ℂ) := if x ^ n = q ^ n then 1 else 0

/-- Count lag products whose nth powers equal that of the reference phase. -/
@[expose]
noncomputable def population (A : G → ℂ) (t : G) (n : ℕ) (q : ℂ) :=
  ∑ x, hit n q (A x * star (A (x * t)))

/-- Pooled multiplicities at products of the reference phase with fifth and cube roots. -/
noncomputable def grid (A B : G → ℂ) (t : G) (q z w : ℂ) : Grid :=
  fun a b => pooled A B t (q * z ^ a.val * w ^ b.val)

private theorem grid_stable (u : Uniform A B) (ne : t ≠ 1) (q : ℂ)
    (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3) :
    Grid.stable (grid A B t q z w) := by
  intro i j a b
  have nz := pow_ne_zero i.val (hz.ne_zero (by decide))
  have shift : z ^ j.val / z ^ i.val ∈ roots 5 := by
    change (z ^ j.val / z ^ i.val) ^ 5 = 1
    rw [div_pow, pow_right_comm z j.val, pow_right_comm z i.val, hz.pow_eq_one,
      one_pow, one_pow, div_one]
  have step (x : ℂ) :
      z ^ j.val / z ^ i.val * (q * z ^ i.val * x) = q * z ^ j.val * x := by
    rw [← mul_assoc, mul_left_comm, div_mul_cancel₀ _ nz]
  have cube (r : ℕ) : (q * z ^ i.val * w ^ r) ^ 3 = (q * z ^ i.val) ^ 3 := by
    rw [mul_pow, letter_pow hw.pow_eq_one, mul_one]
  have eq := u t ne _ _ ((cube a.val).trans (cube b.val).symm) _ shift
  rw [step, step] at eq
  exact eq

private theorem single_coset (x : ℂ) (nz : q ≠ 0) (hz : IsPrimitiveRoot z 5)
    (hw : IsPrimitiveRoot w 3) :
    (∑ i : Fin 5, ∑ j : Fin 3, if x = q * z ^ i.val * w ^ j.val then 1 else 0) =
      hit 15 q x := by
  by_cases eq : x ^ 15 = q ^ 15
  · have same : (x / q) ^ 15 = 1 := by rw [div_pow, eq, div_self (pow_ne_zero _ nz)]
    obtain ⟨a, b, ha, hb, p⟩ := split_fifteen same hz hw
    let i : Fin 5 := ⟨a, ha⟩
    let j : Fin 3 := ⟨b, hb⟩
    have e : x = q * z ^ i.val * w ^ j.val := by
      change x = q * z ^ a * w ^ b
      rw [mul_assoc, p, mul_div_cancel₀ _ nz]
    rw [hit, ite_eq_left eq, e]
    rw [sum_eq_single i]
    · simp [phase_inj nz hz hw]
    · intro r _ ne
      simp [phase_inj nz hz hw, ne.symm]
    simp
  have diff (i j : ℕ) : x ≠ q * z ^ i * w ^ j := by
    rintro rfl
    apply eq
    rw [mul_pow, mul_pow, letter_of_dvd (by decide : 5 ∣ 15) (letter_pow hz.pow_eq_one),
      letter_of_dvd (by decide : 3 ∣ 15) (letter_pow hw.pow_eq_one), mul_one, mul_one]
  simp [diff, hit, eq]

private theorem single_column (x : ℂ) (nz : q ≠ 0) (hz : IsPrimitiveRoot z 5) :
    (∑ i : Fin 5, if x = q * z ^ i.val then 1 else 0) = hit 5 q x := by
  by_cases eq : x ^ 5 = q ^ 5
  · have same : (x / q) ^ 5 = 1 := by rw [div_pow, eq, div_self (pow_ne_zero _ nz)]
    obtain ⟨a, ha, p⟩ := hz.eq_pow_of_pow_eq_one same
    let i : Fin 5 := ⟨a, ha⟩
    have e : x = q * z ^ i.val := by change x = q * z ^ a; rw [p, mul_div_cancel₀ _ nz]
    have inj (j : Fin 5) : x = q * z ^ j.val ↔ j = i := by
      rw [e, mul_right_inj' nz]
      exact ⟨fun t => Fin.ext (hz.pow_inj j.isLt i.isLt t.symm), by rintro rfl; rfl⟩
    simp [inj, hit, eq]
  have diff (i : ℕ) : x ≠ q * z ^ i := by
    rintro rfl
    exact eq (by rw [mul_pow, pow_right_comm, hz.pow_eq_one, one_pow, mul_one])
  simp [hit, eq, diff]

private theorem coset_count (A : G → ℂ) (t : G) (nz : q ≠ 0)
    (hz : IsPrimitiveRoot z 5) (hw : IsPrimitiveRoot w 3) :
    (∑ i : Fin 5, ∑ j : Fin 3, (products t A).count (q * z ^ i.val * w ^ j.val)) =
      population A t 15 q := by
  simp only [products, count_rowBag, occurrences, card_filter, population]
  conv_rhs => enter [2, x]; rw [← single_coset _ nz hz hw]
  rw [sum_comm (s := (univ : Finset G))]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem column_count (A : G → ℂ) (t : G) (nz : q ≠ 0) (hz : IsPrimitiveRoot z 5) :
    (∑ i : Fin 5, (products t A).count (q * z ^ i.val)) = population A t 5 q := by
  simp only [products, count_rowBag, occurrences, card_filter, population]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => single_column _ nz hz

theorem Uniform.balance (u : Uniform A B) (ne : t ≠ 1) (nz : q ≠ 0) (far : q ^ 15 ≠ 1)
    (lim : population A t 15 q + population B t 15 q ≤ 8) :
    Balance (population A t 15 q + population B t 15 q)
      (population A t 5 q + population B t 5 q) := by
  let z := root 5
  let w := root 3
  have hz : IsPrimitiveRoot z 5 := root_primitive 5 (by decide)
  have hw : IsPrimitiveRoot w 3 := root_primitive 3 (by decide)
  have diff (a b : ℕ) : 1 ≠ q * z ^ a * w ^ b := by
    intro eq
    have h := congrArg (· ^ 15) eq
    rw [one_pow, mul_pow, mul_pow, letter_of_dvd (by decide : 5 ∣ 15) (letter_pow hz.pow_eq_one),
      letter_of_dvd (by decide : 3 ∣ 15) (letter_pow hw.pow_eq_one), mul_one, mul_one] at h
    exact far h.symm
  have eq : Grid.total (grid A B t q z w) = population A t 15 q + population B t 15 q := by
    simp only [Grid.total, Grid.row, grid, pooled, ite_eq_right (diff _ _), zero_add,
      sum_add_distrib, coset_count _ _ nz hz hw]
  have first : Grid.first (grid A B t q z w) = population A t 5 q + population B t 5 q := by
    have dd (a : ℕ) : 1 ≠ q * z ^ a := by simpa using diff a 0
    simp only [Grid.first, grid, pooled, ite_eq_right (dd _), zero_add, Fin.val_zero,
      pow_zero, mul_one, sum_add_distrib, column_count _ _ nz hz]
  rw [← eq, ← first]
  exact Grid.balance (grid_stable u ne q hz hw) (eq.trans_le lim)

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
