module

public import ConductorDescent.Interval.Upper.SingletonLabels
public import ConductorDescent.Interval.Upper.ThirtyEight
import Mathlib.Tactic.FinCases

/-!
# Counting the blocks and their labels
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

namespace Triple

/-- Indices of blocks of the indicated prime length. -/
@[expose]
noncomputable def indices (w : Triple k A) (q : ℕ) :=
  univ.filter fun i => w.width i = q

/-- The order and row sign determine the numbers of eleven- and thirteen-blocks. -/
theorem indices_card (two : w.TwoPrimes) :
    (w.indices 11).card + (w.indices 13).card = 3 ∧
    11 * (w.indices 11).card + 13 * (w.indices 13).card + 1 = Fintype.card G + 2 * w.e := by
  have f (i : Fin 3) : (if w.width i = 11 then 1 else 0) + (if w.width i = 13 then 1 else 0)
      = (1 : ℕ) := by rcases two i with a | a <;> simp [a]
  have s (i : Fin 3) :
      11 * (if w.width i = 11 then 1 else 0) + 13 * (if w.width i = 13 then 1 else 0)
      = w.width i := by rcases two i with a | a <;> simp [a]
  rw [indices, indices, card_filter, card_filter, ← sum_add_distrib, sum_congr rfl
    (fun i _ => f i), sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    mul_sum, mul_sum, ← sum_add_distrib, sum_congr rfl (fun i _ => s i), Fin.sum_univ_three]
  exact ⟨rfl, w.length.symm⟩

/-- The qth powers of the rotations of the q-blocks. -/
@[expose]
noncomputable def axis (w : Triple k A) (q : ℕ) :=
  (w.indices q).image fun i => w.phase i ^ q

theorem axis_size (w : Triple k A) (q : ℕ) : (w.axis q).card ≤ (w.indices q).card :=
  card_image_le

theorem axis_mem {i : Fin 3} (h : w.width i = q) : w.phase i ^ q ∈ w.axis q :=
  mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

/-- A set retaining eleven-blocks with a partner of the same label. -/
@[expose]
def Retains (w : Triple k A) (S : Finset ℂ) : Prop :=
  ∀ i j : Fin 3, i ≠ j → w.width i = 11 → w.width j = 11 →
    w.tag i = w.tag j → w.phase i ^ 11 ∈ S

theorem retained (w : Triple k A) : w.Retains (w.axis 11) :=
  fun _ _ _ e _ _ => axis_mem e

theorem isolated (ne : ¬ w.Aligned) :
    ∃ i, ∀ j, w.tag i = w.tag j → i = j := by
  by_cases a : w.tag 0 = w.tag 1
  · have b : w.tag 0 ≠ w.tag 2 := by
      intro h
      exact ne (by intro i j; fin_cases i <;> fin_cases j <;> simp [← h, ← a])
    refine ⟨2, ?_⟩
    intro j
    fin_cases j
    · exact fun h => (b h.symm).elim
    · exact fun h => (b (a.trans h.symm)).elim
    exact fun _ => rfl
  by_cases b : w.tag 0 = w.tag 2
  · refine ⟨1, ?_⟩
    intro j
    fin_cases j
    · exact fun h => (a h.symm).elim
    · exact fun _ => rfl
    exact fun h => (a (b.trans h.symm)).elim
  refine ⟨0, ?_⟩
  intro j
  fin_cases j
  exacts [fun _ => rfl, fun h => (a h).elim, fun h => (b h).elim]

theorem unaligned (ne : ¬ w.Aligned) : ∃ S, w.Retains S ∧ S.card ≤ 2 := by
  obtain ⟨i, iso⟩ := isolated ne
  refine ⟨(univ.erase i).image fun j => w.phase j ^ 11, ?_, card_image_le.trans ?_⟩
  · intro a c diff _ _ eq
    exact mem_image.mpr ⟨a, mem_erase.mpr
      ⟨by rintro rfl; exact diff (iso c eq), mem_univ _⟩, rfl⟩
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

end Triple

end ConductorDescent.Interval.Upper
