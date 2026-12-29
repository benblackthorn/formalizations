module

public import Cyc22PaleyEightNoSpareThreeUpper
public import Cyc22CenteredMinor

import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace ThreeCut

open FiveCut FourCut

open SevenOne

/-- The last row is −5; the three short labels, in fixed order,
are −1,−3,4. Both displayed sums are zero. -/
abbrev frame : Centered.Frame :=
  ⟨-2,3,4,-5,-1,-3,4,by decide,by decide⟩

theorem frame_rows : Centered.OnRows frame R := by decide

theorem frame_short : Centered.OnShort frame T := by
  intro d h
  simpa only [frame,T,Finset.mem_insert,Finset.mem_singleton] using h

theorem frame_long : Centered.OnLong frame T W := by
  intro d h
  rcases Finset.mem_union.mp h with t | t
  · exact Or.inl t
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp t
  rcases frame_short r hr with a | a | a
  · exact Or.inr (Or.inl (congrArg (fun x : F => -2*x) a))
  · exact Or.inr (Or.inr (Or.inl (congrArg (fun x : F => -2*x) a)))
  exact Or.inr (Or.inr (Or.inr (congrArg (fun x : F => -2*x) a)))

/-- The last cofactor is nonzero by its actual signed exponent at 9.
The primitive projective root and scaled character are unchanged. -/
theorem cofactor (q : C22ProjectiveRoot) (p : Ticket) :
    Centered.coM q (p.2.1.val*p.2.2.2.val) frame ≠ 0 := by
  apply Centered.last_ne q (mul_ne_zero p.2.1.ne_zero p.2.2.2.ne_zero) frame 9
  decide

theorem present (q : C22ProjectiveRoot) (p : Ticket) (b : Bool) :
    0 < loss q (sites (mask (p,b))) := by
  refine Centered.actual_positive q frame_rows frame_short frame_long
    p.1 p.2.1.val p.2.2.1 p.2.2.2.val p.2.1.ne_zero (cofactor q p)
    (pack (evenRow p) (oddRow p))
    (if b then pack (longKeys p) (shortKeys p) else pack (shortKeys p) (longKeys p))
    ?_ ?_ ?_
  · rw [pack_even]
  · rw [pack_odd]
  cases b
  · right
    change keys (pack (shortKeys p) (longKeys p)) 0 = shortKeys p ∧
      keys (pack (shortKeys p) (longKeys p)) 1 = longKeys p
    exact ⟨by rw [pack_even],by rw [pack_odd]⟩
  left
  change keys (pack (longKeys p) (shortKeys p)) 0 = longKeys p ∧
    keys (pack (longKeys p) (shortKeys p)) 1 = shortKeys p
  exact ⟨by rw [pack_even],by rw [pack_odd]⟩

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
