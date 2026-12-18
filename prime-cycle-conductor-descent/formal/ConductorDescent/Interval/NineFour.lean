module

public import ConductorDescent.Interval.NineReflection

/-!
# Four lags cannot all be midpoints

After a second translation all four lags are powers with
exponents zero, two, three, four. The last cannot be a
midpoint since the order is at least nine.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G] [Fintype G]

private theorem outside (n : Fintype.card G = 27) {k : G} (ne : k ≠ 1)
    (few : k ≠ (k ^ 2)⁻¹) :
    ¬ Reflects ({1, k ^ 2, (k ^ 2)⁻¹, k} : Finset G) := by
  intro all
  have size : 8 < orderOf k := by
    have dv : orderOf k ∣ Fintype.card G := orderOf_dvd_card
    rw [n] at dv
    have p : orderOf k ≠ 1 := mt orderOf_eq_one_iff.mp ne
    have q : orderOf k ≠ 3 := by
      intro e
      exact few (eq_inv_of_mul_eq_one_left (by
        rw [← pow_succ', show 2 + 1 = 3 from rfl, ← e, pow_orderOf_eq_one]))
    have test : ∀ j : Fin 9, j.val ∣ 27 → j.val = 1 ∨ j.val = 3 := by decide
    by_contra! h
    exact (test ⟨orderOf k, Nat.lt_succ_of_le h⟩ dv).elim p q
  have shifted := all.move (k ^ 2)
  simp only [image_insert, image_singleton, mul_one, mul_inv_cancel, ← pow_add, ← pow_succ,
    Nat.reduceAdd] at shifted
  obtain ⟨x, hx, diff, other⟩ := shifted (k ^ 4) (by simp)
  have ends (v : G) (hv : v ∈ ({k ^ 2, k ^ 4, 1, k ^ 3} : Finset G))
      (no : v ≠ k ^ 4) : ∃ i : ℕ, i ≤ 3 ∧ v = k ^ i := by
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with e | e | e | e
    · exact ⟨2, by decide, e⟩
    · exact (no e).elim
    · exact ⟨0, by decide, e.trans (pow_zero k).symm⟩
    exact ⟨3, by decide, e⟩
  obtain ⟨i, hi, rfl⟩ := ends _ hx diff
  have no : k ^ 4 * (k ^ i)⁻¹ * k ^ 4 ≠ k ^ 4 := fun e =>
    diff (mul_inv_eq_one.mp (mul_right_cancel (e.trans (one_mul _).symm))).symm
  obtain ⟨j, hj, eq⟩ := ends _ other no
  have power : k ^ 8 = k ^ (j + i) := by
    rw [pow_add, ← eq]
    group
  have : 8 = j + i := pow_injOn_Iio_orderOf (x := k) size (show j + i < orderOf k by omega)
    power
  omega

theorem not_four (n : Fintype.card G = 27) {S : Finset G} (h : Reflects S) :
    S.card ≠ 4 := by
  intro card
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have m := h.move x⁻¹
  have size : (S.image (x⁻¹ * ·)).card = 4 := by
    rw [card_image_of_injective _ (fun _ _ e => mul_left_cancel e), card]
  obtain ⟨_, ne, few, eq⟩ := square_shape n m size (mem_image.mpr ⟨x, hx, inv_mul_cancel _⟩)
  rw [eq] at m
  exact outside n ne few m

end ConductorDescent.Interval.Nine
