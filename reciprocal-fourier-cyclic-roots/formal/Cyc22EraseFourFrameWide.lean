module

public import Cyc22EraseFourSeparation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short

namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Schur
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound Recover Short

/-- Normalized minority-only keys. Zero is the actual double, one the actual hole. -/
structure FourKeys (M : Finset Key) : Prop where
  size : M.card = 4
  zero : 0 ∉ M
  one : 1 ∉ M

/-- Two layers obtained by adjoining one and zero to the common set. -/
@[expose] def shape (M : Finset Key) : LayerPair := (insert 1 M, insert 0 M)

theorem positions_wide (A : Finset G) (size : A.card = 11)
    (m : minoritySize A = 5) (single : doubled A = 1) :
    ∃ r : Bool, (Chi.observe r A).1.card = 5 ∧ (Chi.observe r A).2.card = 5 ∧
      ((Chi.observe r A).2 \ (Chi.observe r A).1).card = 1 := by
  have majority : ∃ r : Bool, (Split.layer A r).card = 6 ∧ (Split.layer A (!r)).card = 5 := by
    have both := Split.split_card A
    rw [size] at both
    unfold minoritySize at m
    rcases le_total (Split.layer A false).card (Split.layer A true).card with e | e
    · rw [min_eq_left e] at m
      rw [m] at both
      exact ⟨true, Nat.add_left_cancel
        (show 5 + (Split.layer A true).card = 5 + 6 from both.symm), m⟩
    · rw [min_eq_right e] at m
      rw [m] at both
      exact ⟨false, Nat.add_right_cancel
        (show (Split.layer A false).card + 5 = 6 + 5 from both.symm), m⟩
  obtain ⟨r,h,t⟩ := majority
  have one := (put_sizes r (Chi.observe r A)).2.2
  rw [restore, single] at one
  refine ⟨r,?_,t,one.symm⟩
  change ((Split.layer A r)ᶜ).card = 5
  rw [Finset.card_compl, h]; decide

theorem normalize (p : LayerPair) (a : p.1.card = 5) (b : p.2.card = 5)
    (one : (p.2 \ p.1).card = 1) :
    ∃ (w : MapKey) (M : Finset Key), FourKeys M ∧ p = move w (shape M) := by
  have n := Finset.card_inter_add_card_sdiff p.2 p.1
  rw [one,b] at n
  have four : (p.2 ∩ p.1).card = 4 :=
    Nat.add_right_cancel
        (show (p.2 ∩ p.1).card + 1 = 4 + 1 from n)
  have other : (p.1 \ p.2).card = 1 := by rw [Finset.card_sdiff, a, four]
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp one
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp other
  have m : u ∈ p.2 \ p.1 := by rw [hu]; simp
  have n' : v ∈ p.1 \ p.2 := by rw [hv]; simp
  obtain ⟨u₂,u₁⟩ := Finset.mem_sdiff.mp m
  obtain ⟨v₁,v₂⟩ := Finset.mem_sdiff.mp n'
  have uv : u ≠ v := fun e => v₂ (e ▸ u₂)
  obtain ⟨w,e,f⟩ := ordered_pair uv
  let M := (p.2 ∩ p.1).image (undo w)
  have atKey (x : Key) : x ∈ M ↔ aff w x ∈ p.2 ∩ p.1 := by
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      rw [undo_apply]
      exact hj
    · intro h
      exact Finset.mem_image.mpr ⟨aff w x,h,affine_inj w (undo_apply _ _)⟩
  have sym : Function.Injective (undo w) := by
    intro i j z
    simpa only [undo_apply] using congrArg (aff w) z
  have am : M.image (aff w) = p.2 ∩ p.1 := by
    ext j
    have t := image_at w M (undo w j)
    rw [atKey, undo_apply] at t
    exact t
  have rebuild (X Y : Finset Key) (t : Key) (g : X \ Y = {t}) :
      X = insert t (X ∩ Y) := by
    ext x
    rw [Finset.mem_insert, ← Finset.mem_singleton, ← g, Finset.mem_sdiff, Finset.mem_inter]
    by_cases hx : x ∈ Y <;> simp [hx]
  refine ⟨w,M,⟨?_,?_,?_⟩,?_⟩
  · exact (Finset.card_image_of_injective _ sym).trans four
  · rw [atKey,e]
    exact fun h => u₁ (Finset.mem_inter.mp h).2
  · rw [atKey,f]
    exact fun h => v₂ (Finset.mem_inter.mp h).1
  · apply Prod.ext
    · change p.1 = (insert 1 M).image (aff w)
      rw [Finset.image_insert, f, am, Finset.inter_comm]
      exact rebuild _ _ _ hv
    · change p.2 = (insert 0 M).image (aff w)
      rw [Finset.image_insert, e, am]
      exact rebuild _ _ _ hu

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Schur
end
