module

public import Cyc22EraseFourCore

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Recover
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound

/-- In the frame in which the agreeing dyad is (0,1), use c as the
translation, and sum(core)−4c as the new step. Steps store their predecessor. -/
@[expose] def duplicateMap (c : Key) : MapKey :=
  (c, if c = 4 then 7 else if c = 5 then 3 else if c = 7 then 6 else 2)

/-- Template lookup for the duplicate case from its two positions. -/
@[expose] def duplicateSlot (c t : Key) : Fin 14 :=
  if c = 4 then
    if t = 2 then 3 else if t = 3 then 2 else if t = 6 then 1 else if t = 9 then 0 else 4
  else if c = 5 then
    if t = 2 then 6 else if t = 3 then 9 else if t = 6 then 7 else if t = 9 then 5 else 8
  else if c = 7 then
    if t = 2 then 8 else if t = 3 then 5 else if t = 6 then 7 else if t = 9 then 9 else 6
  else
    if t = 2 then 4 else if t = 3 then 0 else if t = 6 then 1 else if t = 9 then 2 else 3

theorem duplicate_table : ∀ c t : Key, c ∈ core → t ∉ core → t ≠ 0 → t ≠ 1 →
    move (duplicateMap c) (template (duplicateSlot c t)) = (core,{c,t,0,1}) := by
  decide

variable {p : LayerPair} {c a b d : Key}

theorem duplicate (s : Slots p c a b d)
    (eq : ∀ h ∈ p.1, entry h b = entry h d) : Located p := by
  obtain ⟨w, e, f⟩ := ordered_pair s.bd
  have first := complete_pair s.size eq e f
  have atc : undo w c ∈ core := (core_read e f c).mp (eq c s.common)
  have out : undo w a ∉ core := by
    intro ha
    apply s.na
    rw [first]
    exact Finset.mem_image.mpr ⟨undo w a, ha, undo_apply w a⟩
  have n₀ : undo w a ≠ 0 := undo_ne (by rw [e]; exact s.ab)
  have n₁ : undo w a ≠ 1 := undo_ne (by rw [f]; exact s.ad)
  apply placed (w := w) (duplicate_table _ _ atc out n₀ n₁)
  apply Prod.ext
  · exact first.symm
  · simp only [move, Finset.image_insert, Finset.image_singleton, undo_apply, e, f, s.short]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Recover
end
