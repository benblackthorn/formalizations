module

public import Cyc22EraseFourNullLine
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Recover
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound

/-- Layer coordinate for recovering a three-one template. -/
abbrev Key := Frame.K

/-- H is the first set; the actual second set is the common key and three
outside keys. In the minus case swap the column sets before using this chart. -/
structure Slots (p : LayerPair) (c a b d : Key) : Prop where
  size : p.1.card = 4
  common : c ∈ p.1
  short : p.2 = {c, a, b, d}
  na : a ∉ p.1
  nb : b ∉ p.1
  nd : d ∉ p.1
  ab : a ≠ b
  ad : a ≠ d
  bd : b ≠ d

/-- Membership in the affine orbit of one of fourteen templates. -/
@[expose] def Located (p : LayerPair) : Prop :=
  ∃ g : MapKey, ∃ j : Fin 14, move g (template j) = p

theorem choose_step (a : Key) (u : F) (hu : u ≠ 0) :
    ∃ w : MapKey, w.1 = a ∧ step w = u := by
  have all : ∀ t : Key, fld t ≠ 0 → ∃ d : Fin 10, fld d.succ = fld t := by decide
  obtain ⟨d, hd⟩ := all u hu
  exact ⟨(a,d), rfl, hd⟩

theorem ordered_pair {a b : Key} (h : a ≠ b) :
    ∃ w : MapKey, aff w 0 = a ∧ aff w 1 = b := by
  have d : fld b - fld a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  obtain ⟨w, e, f⟩ := choose_step a _ d
  refine ⟨w, (aff_zero w).trans e, ?_⟩
  change fld (aff w 1) = fld b
  rw [aff_one, e, f]
  ring

theorem compose (w v : MapKey) :
    ∃ t : MapKey, ∀ p : LayerPair, move t p = move w (move v p) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨t, a, b⟩ := choose_step (aff w v.1) _ (mul_ne_zero (step_ne w) (step_ne v))
  have eq : aff t = aff w ∘ aff v := by
    funext x
    change fld t.1 + step t * fld x = fld w.1 + step w * (fld v.1 + step v * fld x)
    rw [a, b]
    change fld w.1 + step w * fld v.1 + step w * step v * fld x = _
    ring
  exact ⟨t, fun p => by simp only [move, Finset.image_image, eq]⟩

theorem placed {p p' : LayerPair} {w v : MapKey} {j : Fin 14}
    (h : move v (template j) = p') (e : move w p' = p) : Located p := by
  obtain ⟨g, hg⟩ := compose w v
  exact ⟨g, j, (hg _).trans ((congrArg (move w) h).trans e)⟩

/-- Inverse image of a coordinate under the chosen frame. -/
@[expose] def undo (w : MapKey) (x : Key) : Key := (frame w).symm x

theorem undo_apply (w : MapKey) (x : Key) : aff w (undo w x) = x :=
  (frame w).apply_symm_apply x

theorem undo_ne {w : MapKey} {x t : Key} (h : x ≠ aff w t) : undo w x ≠ t := by
  intro e
  exact h ((undo_apply w x).symm.trans (congrArg (aff w) e))

theorem agree (w : MapKey) (h x y : Key) :
    entry (aff w h) (aff w x) = entry (aff w h) (aff w y) ↔ entry h x = entry h y := by
  rw [entry_move, entry_move]
  have e : chi (step w) * chi (step w) = 1 := unit true w
  constructor
  · intro z
    have u := congrArg (chi (step w) * ·) z
    simpa only [← mul_assoc, e, one_mul] using u
  · exact congrArg (chi (step w) * ·)

theorem restored (w : MapKey) (h x y : Key) :
    entry h (aff w x) = entry h (aff w y) ↔ entry (undo w h) x = entry (undo w h) y := by
  have e := agree w (undo w h) x y
  rw [undo_apply] at e
  exact e

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Recover
end
