module

import RFT41C14Select
public import Cyc22EraseFourPairMirror
public import Cyc22EraseFourPairMask

public section

open Cyc22.Shared93 renaming Key → Z

open RF.T41.Fourteen.Newton renaming opp → other

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Paley
open scoped BigOperators Classical
open scoped Classical ComplexConjugate
open ThirtyOne.Sound
open Cyc22.Rect.Grading.Regular

variable {q : ℂ} {V : Finset G} {r s : Bool} {c : Z}

/-- Grid index with prescribed parity and field coordinate. -/
@[expose] def site (b : Bool) (x : Z) : G := Split.tag b (Cyc22Tiny11.Picks.key x)

/-- This is 2·site r c + 11 on the physical twenty-two labels. -/
@[expose] def axis (r : Bool) (c : Z) : G := site r c + site (!r) c

theorem reflected_label : ∀ (r b : Bool) (c x : Z),
    axis r c - site b (x+c) = site (!b) (-x+c) := by decide

/-- Reference bit reversed on the selected Paley half. -/
@[expose] def bit (r s : Bool) (x : Z) :=
  if Cyc22Tiny11.Picks.key x ∈ half s then !r else r

theorem centred (r s b : Bool) (c x : Z) :
    site b (x+c) ∈ plain r s c ↔ b = bit r s x := by
  change Split.Tiny.marked (stripe r (shift c (half s))) b (x+c) ↔ _
  simp only [stripe_read,shift_read,bit]

theorem centre_member (r s : Bool) (c : Z) :
    site r c ∈ plain r s c ∧ site (!r) c ∉ plain r s c := by
  have e : bit r s 0 = r := (by decide : ∀ a b : Bool, bit a b 0 = a) r s
  have left := centred r s r c 0
  have right := centred r s (!r) c 0
  rw [zero_add,e] at left right
  exact ⟨left.mpr rfl,fun h => other r (right.mp h)⟩

theorem mirror_closed (r s : Bool) (c : Z) :
    ∀ i ∈ plain r s c, i ≠ site r c → axis r c - i ∈ plain r s c := by
  intro i hi ne
  let b := (Split.peel i).1
  let x := Cyc22Tiny11.Picks.residue (Split.peel i).2 - c
  have e : site b (x+c) = i := by
    unfold site x b
    rw [sub_add_cancel,Cyc22Tiny11.Picks.key_residue,Split.tag_peel]
  have select := (centred r s b c x).mp (by rw [e]; exact hi)
  have nx : x ≠ 0 := by
    intro z
    apply ne
    have u : bit r s 0 = r := (by decide : ∀ a b : Bool, bit a b 0 = a) r s
    rw [← e,select,z,u,zero_add]
  have flip : ∀ (a b : Bool) (t : Z), t ≠ 0 → bit a b (-t) = !(bit a b t) := by decide
  rw [← e,reflected_label,centred,flip r s x nx,select]

/-- First factor = selected coordinate of the left vector.
Second factor = transform of the right vector at the unselected mate. -/
theorem centre_product (hq : IsPrimitiveRoot q 22) (h w : G → ℂ)
    (ha : ∀ i, i ∉ plain r s c → h i = 0) (wv : ∀ j, j ∉ V → w j = 0)
    (left : ∀ j ∈ V, atRow q h j = 0)
    (right : ∀ i ∈ plain r s c, atRow q w i = 0) :
    conj (h (site r c)) * atRow q w (site (!r) c) = 0 := by
  have t := point_product hq (mirror_closed r s c) h w ha wv left right
  rwa [axis,add_sub_cancel_left] at t

theorem drop_or_extra (hq : IsPrimitiveRoot q 22) (h w : G → ℂ)
    (ha : ∀ i, i ∉ plain r s c → h i = 0) (wv : ∀ j, j ∉ V → w j = 0)
    (left : ∀ j ∈ V, atRow q h j = 0)
    (right : ∀ i ∈ plain r s c, atRow q w i = 0) :
    h (site r c) = 0 ∨ atRow q w (site (!r) c) = 0 := by
  rcases mul_eq_zero.mp (centre_product hq h w ha wv left right) with z | z
  · apply Or.inl
    simpa using congrArg (fun x : ℂ => conj x) z
  · exact Or.inr z

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Paley
end
