module

public import ConductorDescent.Boundary.Splitting
public import ConductorDescent.Statements.Cycles
public import ConductorDescent.Statements.PowerCounts
import ConductorDescent.Interval.Realization

/-!
# Counts of products in a prime subgroup

Two sites in one coset give a product in the subgroup. Counting this
pointwise and translating on the right bounds the number of such products
at every lag. A cycle of another prime length supplies at most one.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

variable {k p q : ℕ} {G : Type u} [Fintype G]

theorem powerCount_add (q : ℕ) (a : ℂ) (X Y : Multiset ℂ) :
    powerCount q a (X + Y) = powerCount q a X + powerCount q a Y := by
  simp [powerCount]

theorem powerCount_le (q : ℕ) (a : ℂ) (X : Multiset ℂ) : powerCount q a X ≤ X.card := by
  simpa only [powerCount, Multiset.card_map] using Multiset.count_le_card a (X.map (· ^ q))

/-- All entries in one cycle give its marked power. -/
theorem powerCount_cycle (qp : q.Prime) (θ : ℂ) :
    powerCount q (θ ^ q) (cycleBag q θ) = q := by
  conv_rhs => rw [← card_cycleBag q θ, ← Multiset.card_map (· ^ q)]
  rw [powerCount]
  apply Multiset.count_eq_card.mpr
  intro z hz
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
  exact (cycle_power qp hw).symm

/-- A different prime makes the power map injective on the cycle. -/
theorem powerCount_other (hk : k ≠ 0) (qp : q.Prime) (pp : p.Prime) (ne : p ≠ q)
    (a : ℂ) {θ : ℂ} (hθ : θ ∈ roots k) : powerCount q a (cycleBag p θ) ≤ 1 := by
  apply Multiset.nodup_iff_count_le_one.mp
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  rw [Multiset.card_map, card_cycleBag]
  exact distinct_powers hk qp pp ne θ hθ

theorem powerCount_row (q : ℕ) (a : ℂ) (A : G → ℂ) :
    powerCount q a (rowBag A) = ∑ x, if A x ^ q = a then 1 else 0 := by
  rw [powerCount, rowBag, Multiset.map_map, ← rowBag, count_rowBag, occurrences, Finset.card_filter]
  rfl

variable [Group G]

/-- The two distinguished corrections always contribute to the base count. -/
theorem corrected_count (q : ℕ) (A B : G → ℂ) (t : G) :
    powerCount q 1 (rowBag (correctedList A B t)) =
      2 + powerCount q 1 (products t A) + powerCount q 1 (products t B) := by
  rw [powerCount_row, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option,
    products, products, powerCount_row, powerCount_row]
  simp only [correctedList, completedRow, Sum.elim_inl, Sum.elim_inr, Option.elim_none,
    Option.elim_some, one_pow, ite_true]
  rw [add_add_add_comm, one_add_one_eq_two, ← add_assoc]
  rfl

/-- At least twice the population of a single coset minus the row length
products are in the base subgroup, for each individual lag. -/
theorem overlap_bound (hk : k ≠ 0) {A : G → ℂ} (row : IsRow k A) (q : ℕ) (a : ℂ) (t : G) :
    2 * powerCount q a (rowBag A) ≤ Fintype.card G + powerCount q 1 (products t A) := by
  let b := fun x => if A x ^ q = a then 1 else 0
  let d := fun x => if (A x * star (A (x * t))) ^ q = 1 then 1 else 0
  have point (x : G) : b x + b (x * t) ≤ 1 + d x := by
    by_cases left : A x ^ q = a
    · by_cases right : A (x * t) ^ q = a
      · have ne := pow_ne_zero q (letter_ne_zero hk (row (x * t)))
        have eq : (A x * star (A (x * t))) ^ q = 1 := by
          rw [star_eq_inv hk (row _), mul_pow, inv_pow, left, ← right, mul_inv_cancel₀ ne]
        simp only [b, d, left, right, eq, ite_true, le_refl]
      · simp [b, left, right]
    · simp only [b, ite_eq_right left]
      split <;> omega
  have totals := Finset.sum_le_sum (s := Finset.univ) (fun x _ => point x)
  have again : (∑ x, b (x * t)) = ∑ x, b x := Equiv.sum_comp (Equiv.mulRight t) b
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, again, ← two_mul] at totals
  rw [powerCount_row, products, powerCount_row]
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using totals

end ConductorDescent.Interval
