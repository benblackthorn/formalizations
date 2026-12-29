module

public import Cyc22PaleySevenFiveDistinct

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

theorem occurs (q : C22ProjectiveRoot) (r : RowID) (c : ColID) :
    (rowAt r,colAt c) ∈ positiveSites q 7 8 ∧ majority (rowAt r) = 5 := by
  obtain ⟨hu,hm,hd⟩ := row_at r
  obtain ⟨hv,hk,hf⟩ := col_at c
  have ht : doubles (colAt c) ≤ 1 := by rw [hf]; split <;> decide
  have fit : Fits (rowAt r,colAt c) := by
    change majority (rowAt r) + doubles (colAt c) ≤ (colAt c).card ∧
      doubles (rowAt r) + majority (colAt c) ≤ (colAt c).card
    omega
  rw [positiveSites]
  refine ⟨Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hu,hv⟩,fit,?_⟩,hm⟩
  obtain ⟨A,B,h⟩ := slot_channels q r.2.1 c.2.1 (four_ray_ne r.2.2)
    (SixField.step_ne c.2.2) r.1 c.1
  exact positive_of_channels (q := q) (U := rowAt r) (V := colAt c) (A := A) (B := B) h

private theorem placements_iff (q : C22ProjectiveRoot) (U V : Shore) :
    ((U,V) ∈ positiveSites q 7 8 ∧ majority U = 5) ↔
      ∃ t : RowID × ColID, readPair t = (U,V) := by
  constructor
  · rintro ⟨hp,hm⟩
    obtain ⟨b,y,i,c,z,l,hl,hu,hv⟩ := placements hp hm
    obtain ⟨j,rfl⟩ := SixField.step_onto l hl
    exact ⟨((b,y,i),(c,z,j)),Prod.ext hu.symm hv.symm⟩
  intro h
  have g : ∀ p : Masks, (∃ t : RowID × ColID, readPair t = p) →
      p ∈ positiveSites q 7 8 ∧ majority p.1 = 5 := by
    rintro _ ⟨⟨r,c⟩,rfl⟩
    exact occurs q r c
  exact g (U,V) h

private theorem read_iff {p : Masks} :
    p ∈ Finset.univ.image readPair ↔ ∃ t : RowID × ColID, readPair t = p :=
  Finset.mem_image.trans (by simp)

theorem exactly (q : C22ProjectiveRoot) :
    ((positiveSites q 7 8).filter (fun p => majority p.1 = 5)) =
      Finset.univ.image readPair := by
  apply Finset.ext
  intro p
  exact Finset.mem_filter.trans ((placements_iff q p.1 p.2).trans read_iff.symm)

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
