module

import Cyc22EraseFourNullLine
public import Cyc22EraseFourPairCentre
public import Cyc22EraseFourPairRoles
public import Cyc22EraseSquareMatch
public import Cyc22SquareLast

public section

open Cyc22.Shared93 renaming Key → Z

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Paley
open scoped BigOperators Classical
open scoped Classical ComplexConjugate
open ThirtyOne.Sound
open Cyc22.Rect.Grading.Regular

variable {q : ℂ}

theorem no_support (hq : IsPrimitiveRoot q 22) (r s : Bool) (c : Z) (V : Finset G) :
    ¬ fullSupport q (plain r s c,V) := by
  rintro ⟨h,w,hh,hw,th,tw⟩
  have ha (i : G) (a : i ∉ plain r s c) : h i = 0 := by
    by_contra ne
    exact a ((hh i).mp ne)
  have wv (j : G) (v : j ∉ V) : w j = 0 := by
    by_contra ne
    exact v ((hw j).mp ne)
  have l (j : G) (v : j ∈ V) : atRow q h j = 0 := by
    rw [left_sum_read]
    by_contra ne
    exact (th j).mp ne v
  have t (i : G) (a : i ∈ plain r s c) : atRow q w i = 0 := by
    by_contra ne
    exact (tw i).mp ne a
  obtain ⟨inside,outside⟩ := centre_member r s c
  rcases drop_or_extra hq h w ha wv l t with d | e
  · exact (hh _).mpr inside d
  · exact (tw _).mpr outside e

/-- Exercise the actual orientation, not a second multiplicity convention. -/
theorem stationary_only (hq : IsPrimitiveRoot q 22) (p : Fiber q true 2 0) : False := by
  have mem := p.val.property
  unfold original at mem
  have mov : p.val.val ∈ moving q := (Finset.mem_filter.mp mem).1
  obtain ⟨V,r,s,c,_,_,_,ord⟩ := read20 hq p
  rcases ord with e | e
  · rw [e] at mov
    exact no_support hq r s c V ((in_moving hq _ _).mp mov).2.2
  · rw [e] at mov
    exact no_support hq r s c V (swapped ((in_moving hq _ _).mp mov).2.2)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Paley
end
