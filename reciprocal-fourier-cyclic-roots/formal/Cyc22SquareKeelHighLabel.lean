module

public import Cyc22SquareKeelHighCenter

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport hiding Code

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

/-- The two kinds of column frames, half and full. -/
abbrev Reel := HalfFrame ⊕ FullFrame

/-- Whether the column frame is full. -/
@[expose] def highMode : Reel → Bool
  | .inl _ => false
  | .inr _ => true

/-- The affine change of key coordinates specified by a column frame. -/
@[expose] def highCode : Reel → Code
  | .inl y => halfMap y
  | .inr y => fullMap y

/-- The layer bit of a column frame. -/
@[expose] def highBit : Reel → Bool
  | .inl y => y.1
  | .inr y => y.1

/-- Apply a column frame to the two key sets of the configuration p. -/
@[expose] def rear65 (y : Reel) (p : Rig) :=
  bed (highBit y) (travel (highCode y) p.M) (travel (highCode y) p.N)

theorem rear_sizes (y : Reel) {p : Rig} (h : p.ok) :
    (rear65 y p).card=9 ∧ high (rear65 y p)=5 ∧
    shared (rear65 y p)=(p.M∩p.N).card := by
  obtain ⟨m,n,_⟩ := actual_sizes h
  unfold rear65
  rw [bed_size,(bed_view _ _ _).1,(bed_view _ _ _).2,← move_meet]
  simpa only [moved_card,m,n] using (show 5+4=9 ∧ max 5 4=5 ∧
    (p.M∩p.N).card=(p.M∩p.N).card from ⟨rfl,rfl,rfl⟩)

theorem rear_preimage {L : Shore} {b : Bool} {M N : Finset Key}
    (hi : presents L b M N) (m : M.card=5) (n : N.card=4) (v : (M∩N).card≤2) :
    ∃ (y : Reel) (p : Rig),p.ok ∧ highMode y=p.full ∧ rear65 y p=L := by
  by_cases w : (M∩N).card=0
  · obtain ⟨y,a,h,k,w⟩ := Loose.empty_preimage hi m n w
    refine ⟨.inl y,.plain a,k,?_,w⟩
    simp [highMode,Rig.full,h]
  by_cases z : (M∩N).card=1
  · obtain ⟨y,a,i,h,k,w⟩ := Loose.shared_preimage hi m n z
    refine ⟨.inr y,.plain a,k,?_,w⟩
    simp [highMode,Rig.full,h]
  have one : 1 ≤ (M∩N).card := Nat.pos_of_ne_zero w
  have two : 2 ≤ (M∩N).card := Nat.succ_le_of_lt (lt_of_le_of_ne one (Ne.symm z))
  obtain ⟨y,a,k,t⟩ := twin_preimage hi m n (le_antisymm v two)
  exact ⟨.inl y,.twin a,k,rfl,t⟩

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
