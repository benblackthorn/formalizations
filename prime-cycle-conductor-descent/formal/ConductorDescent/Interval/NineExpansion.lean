module

public import ConductorDescent.Interval.Crossings
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# The support of one rectangle

Fixing a single endpoint gives at least the opposite width.
If that width is prime to three, two choices must give
different sets of lags by the period test.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Boundary Finset
open scoped Classical

open scoped Pointwise

/-- A lower bound obtained by varying the first endpoint. -/
@[expose]
def width (a b : ℕ) : ℕ :=
  if b = 0 then 0 else a + if 2 ≤ b ∧ a % 3 ≠ 0 then 1 else 0

variable {G : Type u} [Group G] [Fintype G] {S T E : Finset G}

private theorem copies (n : Fintype.card G = 27)
    (cover : ∀ x ∈ S, ∀ y ∈ T, x * y ∈ E) : width S.card T.card ≤ E.card := by
  by_cases empty : T.card = 0
  · simp [width, empty]
  obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero empty)
  let copy (z : G) := S.image (· * z)
  have size (z) : (copy z).card = S.card :=
    card_image_of_injective _ (fun _ _ e => mul_right_cancel e)
  have sub (z) (hz : z ∈ T) : copy z ⊆ E := image_subset_iff.mpr (fun x hx => cover x hx z hz)
  have bound := card_le_card (sub y hy)
  rw [size] at bound
  rw [width, ite_eq_right empty]
  split
  next both =>
    by_contra! small
    have match_all (z) (hz : z ∈ T) : copy z = E :=
      eq_of_subset_of_card_le (sub z hz) (by rw [size]; omega)
    obtain ⟨z, hz, ne⟩ := exists_mem_ne (s := T) both.1 y
    have cop : S.card.Coprime (Fintype.card G) := by
      rw [n, show 27 = 3 ^ 3 by decide]
      exact ((Nat.prime_three.coprime_iff_not_dvd.mpr
        (fun h => both.2 (Nat.mod_eq_zero_of_dvd h))).symm).pow_right _
    obtain ⟨x, h⟩ := card_pos.mp (cross_pos (S := S) cop
      (show z * y⁻¹ ≠ 1 from mt mul_inv_eq_one.mp ne))
    obtain ⟨hx, out⟩ := mem_filter.mp h
    have mem : x * z ∈ copy y := by rw [match_all y hy]; exact cover x hx z hz
    obtain ⟨w, hw, e⟩ := mem_image.mp mem
    exact mem_compl.mp out (by rw [← mul_assoc, ← e, mul_inv_cancel_right]; exact hw)
  omega

theorem expansion (n : Fintype.card G = 27)
    (cover : ∀ x ∈ S, ∀ y ∈ T, x⁻¹ * y ∈ E) :
    max (width S.card T.card) (width T.card S.card) ≤ E.card := by
  have bound (X Y U : Finset G) (h : ∀ x ∈ X, ∀ y ∈ Y, x⁻¹ * y ∈ U) :
      width X.card Y.card ≤ U.card := by
    rw [← card_inv X]
    apply copies n
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_inv.mp hx
    exact h a ha y hy
  apply max_le (bound S T E cover)
  rw [← card_inv E]
  apply bound
  intro y hy x hx
  exact mem_inv.mpr ⟨_, cover x hx y hy, by simp⟩

end ConductorDescent.Interval.Nine
