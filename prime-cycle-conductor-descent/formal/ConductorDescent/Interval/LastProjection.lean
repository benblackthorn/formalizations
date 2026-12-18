module

public import ConductorDescent.Interval.LastSevenths
import ConductorDescent.SmallNorm.PowerPartition

/-!
# Projection of a complete lag partition

Record the full sevens and the common labels of the two
other kinds of cycles separately. All information needed
below is multiplicity information in the projected list.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {k : ℕ} {X Y Z : Multiset ℂ} {L : List ℕ}

theorem project (hk : k ≠ 0) (pack : Packing k X L)
    (rule : ∀ q ∈ L, q ∣ 1001) (letters : AllLetters 1001 X) :
    ∃ (i : ℕ) (U V : Multiset ℂ),
      X.map (· ^ 143) = i • seven + 11 • U + 13 • V := by
  induction pack with
  | nil => exact ⟨0, 0, 0, by simp⟩
  | @cons p a W M pp _ ha _ ih =>
    obtain ⟨i, U, V, eq⟩ := ih (fun r hr => rule r (List.mem_cons_of_mem _ hr))
      (fun z hz => letters z (Multiset.mem_add.mpr (.inr hz)))
    rw [Multiset.map_add, eq]
    have valid := phase_letter pp (letter_ne_zero hk ha)
      (fun z hz => letters z (Multiset.mem_add.mpr (.inl hz)))
    rcases factors pp (rule p (by simp)) with rfl | rfl | rfl
    · refine ⟨i + 1, U, V, ?_⟩
      rw [project_seven valid, add_smul, one_smul]
      rw [add_comm (i • seven) seven]
      simp only [add_assoc]
    · refine ⟨i, {a ^ 143} + U, V, ?_⟩
      rw [SmallNorm.cycle_repeat pp (by decide), smul_add, Multiset.nsmul_singleton]
      rw [← add_assoc _ _ (13 • V), add_left_comm (Multiset.replicate 11 (a ^ 143))]
    refine ⟨i, U, {a ^ 143} + V, ?_⟩
    rw [SmallNorm.cycle_repeat pp (by decide), smul_add, Multiset.nsmul_singleton]
    rw [add_left_comm (Multiset.replicate 13 (a ^ 143))]

theorem project_size {i : ℕ} (eq : X.map (· ^ 143) = i • seven + 11 • Y + 13 • Z) :
    X.card = 7 * i + 11 * Y.card + 13 * Z.card := by
  have := congrArg Multiset.card eq
  rw [Multiset.card_map, Multiset.card_add, Multiset.card_add, Multiset.card_nsmul,
    Multiset.card_nsmul, Multiset.card_nsmul, seven, card_cycleBag, mul_comm i] at this
  exact this

theorem project_letters {i : ℕ} (letters : AllLetters 1001 X)
    (eq : X.map (· ^ 143) = i • seven + 11 • Y + 13 • Z) : AllLetters 7 Y ∧ AllLetters 7 Z := by
  have all : AllLetters 7 (i • seven + 11 • Y + 13 • Z) := by
    rw [← eq]
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
    exact projected (letters a ha)
  refine ⟨fun z hz => all z ?_, fun z hz => all z ?_⟩
  · exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
      (.inr (Multiset.mem_nsmul.mpr ⟨by decide, hz⟩))))
  exact Multiset.mem_add.mpr (.inr (Multiset.mem_nsmul.mpr ⟨by decide, hz⟩))

end ConductorDescent.Interval.Last
