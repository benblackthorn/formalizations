module

public import ConductorDescent.Interval.Order22Degrees
import ConductorDescent.Interval.PowerImages

/-!
# The two inverse pairs

A class of singleton edges with multiplicity three occurs
once in one row and twice in the other. The latter row
contains an element and its inverse. Its third letter forces
both members of the other pair in the opposite row.
-/

public section

namespace ConductorDescent.Interval.Order22

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {k : ℕ} {X Y : Finset ℂ} {x y : ℂ}

theorem sq_unique (ko : Odd k) (a : IsLetter k x) (b : IsLetter k y)
    (eq : x ^ 2 = y ^ 2) : x = y :=
  equal_powers (Nat.coprime_two_left.mpr ko) (by decide) eq (Eq.trans a (Eq.symm b))

theorem nonfixed (ko : Odd k) (a : IsLetter k x) (ne : x ≠ 1) : x ≠ x⁻¹ := by
  intro eq
  apply ne
  apply sq_unique ko a (one_pow _)
  rw [one_pow, sq]
  exact (congrArg (x * ·) eq).trans (mul_inv_cancel₀ (letter_ne_zero ko.pos.ne' a))

theorem Three.distinct (h : Three k X) (ko : Odd k) (hx : x ∈ X) : x ≠ x⁻¹ :=
  nonfixed ko (h.member x hx) (fun eq => h.away (eq ▸ hx))

private theorem Three.exact (h : Three k X) (ko : Odd k)
    (hx : x ∈ X) (hi : x⁻¹ ∈ X) (hy : y ∈ X) (diff : y ≠ x) (other : y ≠ x⁻¹) :
    X = {x, x⁻¹, y} := by
  symm
  apply eq_of_subset_of_card_le
  · simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hx, hi, hy⟩
  rw [card_insert_of_notMem, card_pair (Ne.symm other), h.size]
  simp only [mem_insert, mem_singleton]
  exact not_or.mpr ⟨h.distinct ko hx, Ne.symm diff⟩

/-- In one row the first letter occurs in both orientations. -/
theorem shape (ko : Odd k) (left : Three k X) (right : Three k Y)
    (rule : ∀ z, starCount X z + starCount Y z = 0 ∨ starCount X z + starCount Y z = 3)
    (hx : x ∈ X) (hi : x⁻¹ ∈ X) :
    ∃ u v, u ∈ X ∧ v ∈ Y ∧ u ≠ v ∧ u ≠ v⁻¹ ∧
      X = {u, u⁻¹, v} ∧ Y = {v, v⁻¹, u} := by
  have small : ({x, x⁻¹} : Finset ℂ).card < X.card :=
    card_le_two.trans_lt (by rw [left.size]; decide)
  obtain ⟨y, hy, out⟩ := exists_mem_notMem_of_card_lt_card small
  obtain ⟨d, e⟩ := not_or.mp (by simpa only [mem_insert, mem_singleton] using out :
    ¬ (y = x ∨ y = x⁻¹))
  have rev : y⁻¹ ∉ X := by
    rw [left.exact ko hx hi hy d e]
    simp only [mem_insert, mem_singleton, inv_eq_iff_eq_inv, inv_inv]
    exact not_or.mpr ⟨e, not_or.mpr ⟨d, left.distinct ko hy⟩⟩
  have both : y ∈ Y ∧ y⁻¹ ∈ Y := by
    have := rule y
    simp only [starCount, hy, rev, ↓reduceIte] at this
    split at this <;> split at this <;> grind
  have primary : x ∈ Y ∨ x⁻¹ ∈ Y := by
    by_contra! absent
    have := rule x
    simp [starCount, hx, hi, absent] at this
  rcases primary with m | m
  · have f : x ≠ y⁻¹ := fun h => e ((inv_eq_iff_eq_inv.mp h.symm))
    exact ⟨x, y, hx, both.1, Ne.symm d, f, left.exact ko hx hi hy d e,
      right.exact ko both.1 both.2 m (Ne.symm d) f⟩
  have g : x⁻¹ ≠ y⁻¹ := fun h => d (inv_inj.mp h.symm)
  exact ⟨x⁻¹, y, hi, both.1, Ne.symm e, g, left.exact ko hi (by rwa [inv_inv]) hy e
    (by rwa [inv_inv]), right.exact ko both.1 both.2 m (Ne.symm e) g⟩

end ConductorDescent.Interval.Order22
