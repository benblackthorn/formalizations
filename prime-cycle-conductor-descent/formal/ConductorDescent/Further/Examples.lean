module

public import ConductorDescent.Further.Bounds
import ConductorDescent.Further.FortyFour
public import ConductorDescent.Further.Matrix.Bound
import ConductorDescent.Boundary.Roots
import Mathlib.Tactic.NormNum.Prime

/-!
# Test the boundary of the numerical range and a ninth-root row

At the first prime above forty there is room for two more terms, but not
three. In the row of length forty-four the two cube roots supply the sum,
and each of the other fourteen cycles uses a primitive ninth root.
-/

public section

namespace ConductorDescent.Examples

open Boundary

/-- Five full cycles fit, and the range stops just after length 207. -/
theorem five_at_forty_one : InPrimaryRange 41 (5 * 41) ∧
    InPrimaryRange 41 207 ∧ ¬ InPrimaryRange 41 208 := by
  refine ⟨five_cycles_in_range 41 (by norm_num) (by decide), ?_⟩
  unfold InPrimaryRange
  decide

/-- The slack has its smallest possible positive value. -/
theorem slack_at_forty_one :
    2 * 207 < (41 : ℕ) ^ 2 ∧
    1 ≤ (41 : ℤ) - 2 * 5 * (5 - 1) ∧
    2 * (2 * 5 - 1) * 2 < ((41 : ℤ) - 2 * 5 * (5 - 1)) * 41 :=
  primary_slack 41 207 (by decide) (by decide) five_at_forty_one.2.1

/-- Compare the two capacity bounds at completed length 207. -/
theorem capacity_at_forty_one :
    (2 * 5 - 2) * (207 - 2) ≤ (2 * ((207 : ℚ) / 41) - 2) * (207 - 2) ∧
    (2 * ((207 : ℚ) / 41) - 2) * (207 - 2) < 41 ^ 2 - 4 * (207 / 41 - 1) :=
  capacity_bound 41 207 (by decide) (by decide) five_at_forty_one.2.1

/-- Compare the two constructions on the same number of slots. -/
theorem four_slots :
    (∃ (n : ℕ) (M : Comparisons 4 n), HasCross M ∧ IsSmithExponent M 25) ∧
    ∃ (n : ℕ) (M : Comparisons 4 n), HasCross M ∧ IsSmithExponent M 19 :=
  ⟨sharp_comparison_bound 4 (by decide), Further.Doubling.nineteen⟩

open Further.Doubling in
/-- Test the odd divisor bound at equality and the prime bound on the variant. -/
theorem sharp_and_prime :
    let e := (Fintype.equivFin (Index 2)).symm
    (∃ d, IsSmithExponent (matrix false e) d ∧ 25 ∣ d ∧ d ≤ comparisonBound 4) ∧
      IsSmithExponent (matrix true e) 19 ∧
        IsGreatest {q : ℕ | q.Prime ∧ Odd q ∧ q ∣ 19} 19 := by
  intro e
  obtain ⟨d, h, _, odd⟩ := comparison_torsion 4 _ (matrix false e)
  have eq : d = 25 := by
    have hd : IsSmithExponent (matrix false e) 25 := exponent e false
    exact Nat.le_antisymm (h.2.2 _ hd.1 hd.2.1) (hd.2.2 _ h.1 h.2.1)
  have dvd : 25 ∣ d := by rw [eq]
  have short : IsSmithExponent (matrix true e) 19 := exponent e true
  have parity : Odd d := by rw [eq]; decide
  exact ⟨⟨d, h, dvd, odd (cross e false (by decide)) d parity (dvd_refl d)⟩,
    short, ⟨by norm_num, by decide, dvd_refl 19⟩,
    fun q hq => four_slot_primes.1 _ _ _ q short hq.1 hq.2.1 hq.2.2⟩

private abbrev Sites := Fin 2 ⊕ Fin 14 × Fin 3

private noncomputable def nineRow : Sites → ℂ :=
  Sum.elim (fun i => root 3 ^ (i.val + 1)) (fun i => root 9 * root 3 ^ i.2.val)

private theorem nine_sum : rowSum nineRow = -1 := by
  have eq : 1 + root 3 + root 3 ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using (root_primitive 3 (by decide)).geom_sum_eq_zero (by decide)
  rw [rowSum, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two]
  have block (i : Fin 14) : (∑ j : Fin 3, nineRow (.inr (i, j))) = 0 := by
    rw [Fin.sum_univ_three]
    change root 9 * root 3 ^ 0 + root 9 * root 3 ^ 1 + root 9 * root 3 ^ 2 = 0
    rw [← mul_add, ← mul_add, pow_zero, pow_one, eq, mul_zero]
  simp only [block, Finset.sum_const_zero, add_zero]
  change root 3 ^ 1 + root 3 ^ 2 = -1
  rw [pow_one]
  linear_combination eq

private theorem nine_letters : IsRow 9 nineRow := by
  have h := letter_of_dvd (by decide : 3 ∣ 9) (root_primitive 3 (by decide)).pow_eq_one
  rintro (i | i)
  · exact letter_pow h
  change (root 9 * root 3 ^ i.2.val) ^ 9 = 1
  rw [mul_pow, (root_primitive 9 (by decide)).pow_eq_one, one_mul]
  exact letter_pow h

/-- A row with a genuine increase in the required exponent. -/
theorem ninth_roots_at_forty_four :
    ∃ W : ((Fin 2 ⊕ Fin 14 × Fin 3) → ℂ),
      IsRow 9 W ∧ rowSum W = -1 ∧ ¬ IsRow 3 W ∧
      SplitsIntoCycles 15 3 (completedRow W) ∧ rowConductor W = 9 := by
  have smaller : ¬ IsRow 3 nineRow := by
    intro row
    have h := row (.inr (0, 0))
    change (root 9 * root 3 ^ 0) ^ 3 = 1 at h
    rw [pow_zero, mul_one, (root_primitive 9 (by decide)).pow_eq_one_iff_dvd] at h
    exact (by decide : ¬ 9 ∣ 3) h
  obtain ⟨_, split, _, b, _, le, eq, iff⟩ :=
    row_at_forty_four 3 2 Sites Nat.prime_three (by decide) (by decide)
      (by simp [Sites]) nineRow nine_letters nine_sum
  have two : b = 2 := by
    have gt : ¬ b ≤ 1 := fun h => smaller (by simpa using (iff 1).mpr h)
    omega
  exact ⟨nineRow, nine_letters, nine_sum, smaller, split, by rw [eq, two]; decide⟩

end ConductorDescent.Examples
