module

public import Cyc22EraseFourWeighted

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Recover
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound

/-- Existence of four positions and coefficients satisfying the packet conditions. -/
@[expose] def Contact (p : LayerPair) : Prop :=
  ∃ (c a b d : Key) (u x y z : ℂ), Packet p c a b d u x y z

theorem Contact.locate {p : LayerPair} (h : Contact p) : Located p := by
  obtain ⟨_, _, _, _, _, _, _, _, r⟩ := h
  exact r.locate

/-- Invert Chi.observe on all original masks, not merely on emitted ones. -/
theorem restore (k : Bool) (A : Finset G) : put k (Chi.observe k A) = A := by
  ext i
  rcases positions k i with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [long_at]
    simp [Chi.observe, Split.in_layer]
  · rw [short_at]
    exact Split.in_layer A (!k) t

theorem read_wider {r s : Bool} {w : MapKey} {A : Finset G}
    (e : Chi.observe r A = move w (row s)) : wider r s w = A := by
  rw [wider, ← e, restore]

theorem read_narrower {k s : Bool} {V : Finset G}
    (h : Contact (facing s (Chi.observe k V))) :
    ∃ (g : MapKey) (j : Fin 14), narrower k s g j = V := by
  obtain ⟨g, j, f⟩ := h.locate
  have e : move g (column s j) = Chi.observe k V := by
    cases s
    · exact congrArg Prod.swap f
    · exact f
  exact ⟨g, j, by rw [narrower, e, restore]⟩

/-- Read an actual wide-shore sign and a character dependence on the
other shore. No template number or target cardinality is part of this test. -/
@[expose] def Screen (p : Point) : Prop :=
  ∃ (o r k s : Bool) (w : MapKey),
    Chi.observe r (if o then p.2 else p.1) = move w (row s) ∧
    Contact (facing s (Chi.observe k (if o then p.1 else p.2)))

theorem recover_original {p : Point} (h : Screen p) : ∃ a : Code, emit a = p := by
  obtain ⟨o, r, k, s, w, hw, hc⟩ := h
  obtain ⟨g, j, hn⟩ := read_narrower hc
  have ew := read_wider hw
  refine ⟨(o,r,k,s,w,g,j), ?_⟩
  cases o
  · exact Prod.ext ew hn
  · exact Prod.ext hn ew

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Recover
end
