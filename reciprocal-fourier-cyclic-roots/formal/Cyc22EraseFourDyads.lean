module

public import Cyc22EraseFourDuplicate

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Recover
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound

/-- Affine key assigned to a dyad by its core position. -/
@[expose] def dyadMap (k : Key) : MapKey :=
  (0, if k = 4 then 8 else if k = 5 then 7 else if k = 7 then 5 else 4)

/-- One of the last four template indices assigned to a dyad. -/
@[expose] def dyadSlot (k : Key) : Fin 14 :=
  if k = 4 then 10 else if k = 5 then 11 else if k = 7 then 12 else 13

/-- Check the remaining two labels only after fixing the ordered c,b dyad
and recovering the one omitted member k of its agreement core. -/
@[expose] def Test (k : Key) : Prop :=
  ∀ a d : Key, a ≠ 0 → a ≠ 1 → d ≠ 0 → d ≠ 1 →
    entry 0 a ≠ entry 0 d →
    (∀ h ∈ core.erase k, entry h a = entry h d) →
    move (dyadMap k) (template (dyadSlot k)) =
      (insert 0 (core.erase k), {0, a, 1, d})

theorem dyad_table (k : Key) (hk : k ∈ core) : Test k := by
  have h : ∀ i ∈ core, i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8 := by decide
  rcases h k hk with rfl | rfl | rfl | rfl <;> unfold Test <;> decide

variable {p : LayerPair} {c a b d : Key}

theorem paired_dyads (s : Slots p c a b d) (opp : entry c a ≠ entry c d)
    (pair : ∀ h ∈ p.1, h ≠ c → entry h c = entry h b ∧ entry h a = entry h d) :
    Located p := by
  have cb : c ≠ b := fun h => s.nb (h ▸ s.common)
  obtain ⟨w, e, f⟩ := ordered_pair cb
  obtain ⟨k, hk, first⟩ := with_hole s.size s.common (fun h hh n => (pair h hh n).1) e f
  have a₀ : undo w a ≠ 0 := undo_ne (by rw [e]; exact fun h => s.na (h.symm ▸ s.common))
  have a₁ : undo w a ≠ 1 := undo_ne (by rw [f]; exact s.ab)
  have d₀ : undo w d ≠ 0 := undo_ne (by rw [e]; exact fun h => s.nd (h.symm ▸ s.common))
  have d₁ : undo w d ≠ 1 := undo_ne (by rw [f]; exact Ne.symm s.bd)
  have mismatch : entry 0 (undo w a) ≠ entry 0 (undo w d) := by
    intro bad
    apply opp
    have h := (agree w 0 _ _).mpr bad
    rwa [e, undo_apply, undo_apply] at h
  have match_on (i : Key) (m : i ∈ core.erase k) :
      entry i (undo w a) = entry i (undo w d) := by
    have mem : aff w i ∈ p.1 := by
      rw [first]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, m, rfl⟩))
    have ne : aff w i ≠ c := by
      rw [← e]
      intro same
      have u := (Finset.mem_erase.mp m).2
      rw [affine_inj w same] at u
      exact (by decide : (0 : Key) ∉ core) u
    rw [← agree w, undo_apply, undo_apply]
    exact (pair _ mem ne).2
  apply placed (w := w) (dyad_table k hk _ _ a₀ a₁ d₀ d₁ mismatch match_on)
  apply Prod.ext
  · simp only [move, Finset.image_insert, e, first]
  · simp only [move, Finset.image_insert, Finset.image_singleton, e, f, undo_apply, s.short]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Recover
end
