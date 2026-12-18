module

public import ConductorDescent.Interval.Upper.MixedCapacity
import ConductorDescent.ShortSums.Bags

/-!
# Counting the thirteen-cycles missed by the block directions
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

variable {S T F D Z : Finset ℂ}

/-- Entries whose thirteenth powers lie outside `D`. In a union of
thirteen-cycles this selects whole cycles. -/
@[expose]
noncomputable def off (D : Finset ℂ) (X : Multiset ℂ) :=
  X.filter fun a => a ^ 13 ∉ D

theorem off_uniform (h : Uniform k 13 X) (D : Finset ℂ) : Uniform k 13 (off D X) := by
  induction h with
  | nil => rw [off, Multiset.filter_zero]; exact .nil
  | @cons p a qp dv ha hr Y _ ih =>
    subst p
    rw [off, Multiset.filter_add]
    by_cases yes : a ^ 13 ∈ D
    · rw [Multiset.filter_eq_nil.mpr (fun x hx => not_not.mpr (by rwa [cycle_power qp hx])),
        zero_add]
      exact ih
    rw [Multiset.filter_eq_self.mpr fun x hx => by rwa [cycle_power qp hx]]
    exact LengthCycles.cons (P := (· = 13)) 13 a qp dv ha rfl ih

theorem off_size (D : Finset ℂ) (X : Multiset ℂ) :
    (off D X).card = outside 13 D X := by
  rw [off, outside, Multiset.filter_map, Multiset.card_map]
  rfl

/-- Only products whose thirteenth power lies in Z and whose eleventh
power lies outside F are counted here. -/
@[expose]
noncomputable def retained (F Z : Finset ℂ) (X : Multiset ℂ) :=
  (X.filter fun x => x ^ 13 ∈ Z ∧ x ^ 11 ∉ F).card

theorem retained_le (sub : X ≤ Y) (F : Finset ℂ) :
    outside 11 F X ≤ retained F (powerImage 13 X) Y := by
  rw [outside, Multiset.filter_map, Multiset.card_map, retained]
  apply Multiset.card_le_card
  apply le_trans _ (Multiset.filter_le_filter _ sub)
  apply (Multiset.le_filter).mpr
  exact ⟨Multiset.filter_le _ _, fun z hz => ⟨Multiset.mem_toFinset.mpr
    (Multiset.mem_map.mpr ⟨z, (Multiset.mem_filter.mp hz).1, rfl⟩), (Multiset.mem_filter.mp hz).2⟩⟩

variable [Group G] {t : G}

theorem retained_products (F Z : Finset ℂ) (A : G → ℂ) (t : G) :
    retained F Z (products t A) = (univ.filter fun x =>
      (A x * star (A (x * t))) ^ 13 ∈ Z ∧ (A x * star (A (x * t))) ^ 11 ∉ F).card := by
  rw [retained, products, rowBag, Multiset.filter_map, Multiset.card_map]
  rfl

theorem selected_upper (hk : k ≠ 0) (pair : (A, B) ∈ legendrePairs k G)
    (first : w.TwoPrimes) (last : v.TwoPrimes) (a : w.Retains S) (c : v.Retains T)
    (away : ∀ z ∈ Z, z ∉ fixed (w.axis 13) (v.axis 13))
    (roots : ∀ z ∈ Z, z ^ 11 = 1) (t : G) :
    retained (fixed S T) Z (rowBag (correctedList A B t)) ≤
      (w.mixedDirections.card + v.mixedDirections.card) * Z.card +
        2 * (1 - w.e) + 2 * (1 - v.e) := by
  obtain ⟨u⟩ := locate w
  obtain ⟨y⟩ := locate v
  have split : retained (fixed S T) Z (rowBag (correctedList A B t)) =
      retained (fixed S T) Z (products t A) + retained (fixed S T) Z (products t B) := by
    rw [ShortSums.corrected_bag]
    simp [retained, fixed_one]
  rw [split, retained_products, retained_products, add_mul]
  have l := u.capacity hk pair.1 first a fixed_one (left_ratios (T := T))
    fixed_one (left_ratios (T := v.axis 13)) away roots t
  have r := y.capacity hk pair.2.1 last c fixed_one (right_ratios (S := S))
    fixed_one (right_ratios (S := w.axis 13)) away roots t
  exact (Nat.add_le_add l r).trans (by rw [add_add_add_comm, ← add_assoc])

end ConductorDescent.Interval.Upper
