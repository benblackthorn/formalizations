module

public import Cyc22SquareTenLocate

import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
namespace Residue

/-- After sending two specified labels to zero and one, no transpose or
independent sign is used to place the remaining key. -/
theorem third_at (a : Z) (nz : a ≠ 0) (ne : a ≠ 1) :
    ∃ (v : Frame.MapKey) (t : Bool), ({0,1,a}:Finset Z) = push v (triple t) := by
  have rest : ∀ x : Z, x ≠ 0 → x ≠ 1 →
    x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 := by decide
  rcases rest a nz ne with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨(1,0),false,by decide⟩
  · exact ⟨(5,2),true,by decide⟩
  · exact ⟨(9,0),true,by decide⟩
  · exact ⟨(2,6),true,by decide⟩
  · exact ⟨(6,5),false,by decide⟩
  · exact ⟨(10,3),true,by decide⟩
  · exact ⟨(3,9),true,by decide⟩
  · exact ⟨(7,7),true,by decide⟩
  · exact ⟨(0,0),false,by decide⟩

theorem locate3 (Y : Finset Z) (s : Y.card=3) :
    ∃ (w : Frame.MapKey) (t : Bool), Y = push w (triple t) := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp s
  obtain ⟨w,x,y⟩ := endpoint ab
  obtain ⟨z,hz⟩ := (frame w).surjective c
  change Frame.aff w z = c at hz
  have nz : z ≠ 0 := fun h => ac (x.symm.trans ((congrArg (Frame.aff w) h.symm).trans hz))
  have ne : z ≠ 1 := fun h => bc (y.symm.trans ((congrArg (Frame.aff w) h.symm).trans hz))
  obtain ⟨v,t,eq⟩ := third_at z nz ne
  obtain ⟨u,hu⟩ := merge w v
  refine ⟨u,t,?_⟩
  rw [←hu,←eq]
  unfold push
  erw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,x,y,hz]

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
