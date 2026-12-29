module

public import Cyc22EraseFourCharacter

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Chi
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame

/-- Orientation of the two layers in the character calculation. -/
@[expose] def facing (plus : Bool) (p : LayerPair) : LayerPair := if plus then p else p.swap

theorem facing_column (plus : Bool) (w : MapKey) (j : Fin 14) :
    facing plus (move w (column plus j)) = move w (template j) := by
  cases plus <;> rfl

theorem support_move (w : MapKey) {p : LayerPair} {c : K} {s : Pick}
    (h : Supported p c s) : Supported (move w p) (aff w c) (shift w s) := by
  obtain ⟨a, b, d, f, g, l, m, ab, ac, ad⟩ := h
  have mem {S : Finset K} {x : K} (h : x ∈ S) : aff w x ∈ S.image (aff w) :=
    Finset.mem_image.mpr ⟨x, h, rfl⟩
  have ne {x y : K} (h : x ≠ y) : aff w x ≠ aff w y := fun e => h (affine_inj w e)
  exact ⟨mem a, mem b, mem d, mem f, mem g, mem l, mem m, ne ab, ne ac, ne ad⟩

theorem rail_move (plus : Bool) (w : MapKey) (c h : K) (s : Pick) :
    rail (aff w c) (shift w s) (side plus (aff w h)) =
      factor plus w * rail c s (entry h) := by
  simp only [rail, shift, side_move, ← mul_sub]
  rw [mul_left_comm (2 : ℤ) (factor plus w), mul_add]

theorem minor_move (plus : Bool) (w : MapKey) (c : K) (s : Pick) :
    minor (aff w c) (shift w s) (side plus) = minor c s entry := by
  have scaled (a b : ℤ) : factor plus w * a * (factor plus w * b) = a * b := by
    rw [mul_mul_mul_comm, unit, one_mul]
  simp only [minor, shift, side_move, ← mul_sub, scaled]

/-- Both signs have an actual nonzero zero-mass character relation, and
an independent two-square minor. The minus relation is on H, not on I. -/
structure Witness (plus : Bool) (p : LayerPair) (c : K) (s : Pick) : Prop where
  support : Supported (facing plus p) c s
  mass : rail c s (fun _ => 1) = 0
  marked : rail c s (fun i => if s.a = i then 1 else 0) = 1
  response : ∀ h ∈ (facing plus p).1, rail c s (side plus h) = 0
  independent : minor c s (side plus) ≠ 0

theorem transmitted (plus : Bool) (w : MapKey) (j : Fin 14) :
    Witness plus (move w (column plus j)) w.1 (shift w (pick j)) := by
  have hs : Supported (facing plus (move w (column plus j))) w.1 (shift w (pick j)) := by
    rw [facing_column]
    simpa only [aff_zero] using support_move w (support j)
  refine ⟨hs, zero_mass _ _, one_coordinate hs, ?_, ?_⟩
  · rw [facing_column]
    intro h hh
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hh
    have e := rail_move plus w 0 x (pick j)
    rw [aff_zero, vanishes j x hx, mul_zero] at e
    exact e
  · rw [← aff_zero w, minor_move]
    exact minor_nonzero j

/-- Recover missing long keys and present short keys directly from a physical mask. -/
@[expose] def observe (r : Bool) (A : Finset G) : LayerPair :=
  ((Split.layer A r)ᶜ, Split.layer A (!r))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Chi
end
