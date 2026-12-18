module

public import ConductorDescent.Further.AtFortyFour.Periods
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Doubling a mask along a quotient involution

If a translate is disjoint and its square is a period, adjoining
the translate preserves the overlap condition and at least doubles
the number of periods.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- Every overlap of the set with a translate, including itself, has size divisible by five. -/
@[expose]
def Mask (s : Finset G) : Prop := ∀ t, 5 ∣ (s ∩ move s t).card

omit [DecidableEq G] in
theorem larger [Fintype G] (s r : Finset G) (incl : periods s ≤ periods r)
    (t : G) (out : t ∉ periods s) (inside : t ∈ periods r) :
    2 * Nat.card (periods s) ≤ Nat.card (periods r) := by
  have lt : Nat.card (periods s) < Nat.card (periods r) := by
    have h : (periods s : Set G) ⊂ (periods r : Set G) :=
      ⟨incl, fun wrong => out (wrong inside)⟩
    exact Set.ncard_lt_ncard h
  obtain ⟨k, eq⟩ := Subgroup.card_dvd_of_le incl
  have min : 2 ≤ k := by
    by_contra! bad
    rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;> simp_all
  rw [eq, mul_comm]
  exact Nat.mul_le_mul_left _ min

omit [DecidableEq G] in
theorem involution [Fintype G] (s : Finset G) (h : 2 ∣ Nat.card (G ⧸ periods s)) :
    ∃ t : G, t ∉ periods s ∧ t*t ∈ periods s := by
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' 2 h
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective a
  refine ⟨t, ?_, ?_⟩
  · intro bad
    rw [(QuotientGroup.eq_one_iff _).mpr bad, orderOf_one] at ha
    contradiction
  · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, ← pow_two, ← ha, pow_orderOf_eq_one]

theorem inter_period (s : Finset G) (t : G) :
    periods s ≤ periods (s ∩ move s t) := by
  intro u hu x
  simp only [mem_inter, mem_move, hu x, mul_right_comm x u t, hu (x*t)]

theorem double_period (s : Finset G) (t : G) (square : t*t ∈ periods s) :
    t ∈ periods (s ∩ move s t) ∧ t ∈ periods (s ∪ move s t) := by
  constructor
  · intro x
    simp only [mem_inter, mem_move, mul_assoc x t t, square x, and_comm]
  · intro x
    simp only [mem_union, mem_move, mul_assoc x t t, square x, or_comm]

theorem union_period (s : Finset G) (t : G) :
    periods s ≤ periods (s ∪ move s t) := by
  intro u hu x
  simp only [mem_union, mem_move, hu x, mul_right_comm x u t, hu (x*t)]

omit [CommGroup G] in
private theorem union_count (a b r : Finset G) (dis : Disjoint a b) :
    ((a ∪ b) ∩ r).card = (a ∩ r).card + (b ∩ r).card := by
  have h : (a ∪ b) ∩ r = (a ∩ r) ∪ (b ∩ r) := by
    ext x
    simp [or_and_right]
  rw [h, card_union_of_disjoint
    (Disjoint.mono inter_subset_left inter_subset_left dis)]

private theorem double_count (s : Finset G) (t y : G) (dis : Disjoint s (move s t)) :
    ((s ∪ move s t) ∩ move s y).card = (s ∩ move s y).card + (s ∩ move s (t⁻¹*y)).card := by
  rw [union_count _ _ _ dis, ← size_move (s ∩ move s (t⁻¹*y)) t]
  congr 2
  ext x
  simp only [mem_move, mem_inter, mul_assoc, mul_inv_cancel_left]

theorem double_mask (s : Finset G) (t : G) (dis : Disjoint s (move s t)) (test : Mask s) :
    Mask (s ∪ move s t) := by
  intro y
  have sep : Disjoint (move s y) (move s (y*t)) := by
    rw [disjoint_left] at dis ⊢
    simp only [mem_move, ← mul_assoc]
    exact fun x h => fun b => dis h ((mem_move _ _ _).mpr b)
  have spread : move (s ∪ move s t) y = move s y ∪ move s (y*t) := by
    ext x
    simp only [mem_move, mem_union, mul_assoc]
  rw [spread, inter_comm, union_count _ _ _ sep, inter_comm (move s y),
    inter_comm (move s (y*t)), double_count _ _ _ dis, double_count _ _ _ dis]
  exact dvd_add (dvd_add (test _) (test _)) (dvd_add (test _) (test _))

end ConductorDescent.FortyFour
