module

public import ConductorDescent.Statements.FirstExamples
import ConductorDescent.Boundary.Roots

/-!
# Equality in the missing-letter bound

On a product of a third root and a fifth root, the powers ten and six
recover the two factors. Counting the products as a set therefore gives
the same answer as counting the indexed terms in the double sum.
-/

public section

namespace ConductorDescent

open Boundary

private noncomputable def entry (n : ℕ) (i : Fin n) := root (n+1) ^ (i.val+1)

private theorem entry_mem {n : ℕ} (i : Fin n) : entry n i ∈ roots (n+1) :=
  letter_pow (root_primitive _ (by omega)).pow_eq_one

private theorem entry_ne {n : ℕ} (i : Fin n) : entry n i ≠ 1 :=
  (root_primitive _ (by omega)).pow_ne_one_of_pos_of_lt (by omega) (by omega)

private theorem entry_inj (n : ℕ) : Function.Injective (entry n) := by
  intro i j h
  have := (root_primitive (n+1) (by omega)).pow_inj
    (show i.val + 1 < n+1 by omega) (show j.val + 1 < n+1 by omega) h
  exact Fin.ext (Nat.succ.inj this)

private theorem entry_surj {n : ℕ} {z : ℂ} (hz : z ∈ roots (n+1)) (ne : z ≠ 1) :
    ∃ i, entry n i = z := by
  obtain ⟨j, hj, rfl⟩ := (root_primitive (n+1) (by omega)).eq_pow_of_pow_eq_one hz
  cases j with
  | zero => exact (ne (pow_zero _)).elim
  | succ i => exact ⟨⟨i, by omega⟩, rfl⟩

private theorem entry_sum (n : ℕ) (pos : 0 < n) : (∑ i, entry n i) = -1 := by
  have z := (root_primitive (n+1) (by omega)).geom_sum_eq_zero (by omega)
  rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ] at z
  simp only [Fin.val_zero, pow_zero, Fin.val_succ] at z
  exact eq_neg_of_add_eq_zero_right z

private noncomputable def pairEntry (ij : Fin 2 × Fin 4) :=
  entry 2 ij.1 * entry 4 ij.2

private theorem third (x : Fin 2 × Fin 4) : pairEntry x ^ 10 = entry 2 x.1 := by
  have h : entry 2 x.1 ^ 3 = 1 := entry_mem _
  have g : entry 4 x.2 ^ 5 = 1 := entry_mem _
  rw [pairEntry, mul_pow, show 10 = 3 * 3 + 1 from rfl, pow_succ, pow_mul, h, one_pow,
    one_mul, show 3 * 3 + 1 = 5 * 2 from rfl, pow_mul, g, one_pow, mul_one]

private theorem fifth (x : Fin 2 × Fin 4) : pairEntry x ^ 6 = entry 4 x.2 := by
  have h : entry 2 x.1 ^ 3 = 1 := entry_mem _
  have g : entry 4 x.2 ^ 5 = 1 := entry_mem _
  rw [pairEntry, mul_pow, show 6 = 3 * 2 from rfl, pow_mul, h, one_pow, one_mul,
    show 3 * 2 = 5 + 1 from rfl, pow_succ, g, one_mul]

/-- The eight products are distinct and exhaust the indicated set. -/
theorem sharp_shortage :
    ∃ Y : Finset ℂ, (∀ z, z ∈ Y ↔ ProductLetters z) ∧
      (∀ z ∈ Y, z ∈ roots 15) ∧ (1 : ℂ) ∉ Y ∧ (∑ z ∈ Y, z) = 1 ∧
      Y.card = 8 ∧ Y.card = (3 - 1) * (5 - 1) := by
  classical
  have inj : Function.Injective pairEntry := by
    intro i j h
    apply Prod.ext
    · apply entry_inj 2
      rw [← third, ← third, h]
    · apply entry_inj 4
      rw [← fifth, ← fifth, h]
  let Y := Finset.univ.image pairEntry
  have card : Y.card = 8 := by simp [Y, Finset.card_image_of_injective _ inj]
  refine ⟨Y, ?_, ?_, ?_, ?_, card, card⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨_, entry_mem x.1, entry_ne _, _, entry_mem x.2, entry_ne _, rfl⟩
    · rintro ⟨a, ha, h, b, hb, k, rfl⟩
      obtain ⟨i, rfl⟩ := entry_surj (n := 2) ha h
      obtain ⟨j, rfl⟩ := entry_surj (n := 4) hb k
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  · intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    change (entry 2 x.1 * entry 4 x.2) ^ 15 = 1
    rw [mul_pow, letter_of_dvd (show 3 ∣ 15 by decide) (entry_mem x.1),
      letter_of_dvd (show 5 ∣ 15 by decide) (entry_mem x.2), one_mul]
  · intro h
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    apply entry_ne x.1
    rw [← third, hx, one_pow]
  · unfold Y
    rw [Finset.sum_image inj.injOn, Fintype.sum_prod_type]
    simp only [pairEntry, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [entry_sum 2 (by decide), entry_sum 4 (by decide)]
    norm_num

theorem sharp_shortage_statement : SharpShortage := sharp_shortage

end ConductorDescent
