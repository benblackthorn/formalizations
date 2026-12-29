module

public import Cyc22BandEight64NoHoleRowMount
public import Cyc22BandEight64NoHoleInverseBlocks

public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Orders

variable {U V : Shore} {a : Fin 2}

theorem long_mount (L : Orders U V a) :
    keys U a = mount L.mid L.step (Finset.univ.image (firstSix L.x)) := by
  have back (i : Fin 6) : (L.X i).val = L.mid + L.step * firstSix L.x i := by
    have h := L.physical_row (i.castAdd 2)
    unfold rows at h
    rw [joined_left,onLayer_residue] at h
    exact h
  ext y
  rw [mount,Finset.mem_image]
  constructor
  · intro hy
    obtain ⟨i,hi⟩ := L.X.surjective ⟨y,hy⟩
    refine ⟨firstSix L.x i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
    rw [← back,hi]
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [← back]
    exact (L.X i).property

theorem short_mount (L : Orders U V a) :
    keys U (opp a) = shortPair L.mid L.step := by
  have back (i : Fin 2) :
      (L.Y i).val = L.mid + L.step * L.x (Fin.natAdd 6 i) := by
    have h := L.physical_row (Fin.natAdd 6 i)
    unfold rows at h
    rw [joined_right,onLayer_residue] at h
    exact h
  have left : (L.Y 0).val = L.mid+L.step := by
    rw [back,show Fin.natAdd 6 (0 : Fin 2) = (6 : Fin 8) by rfl,L.dyad.1,mul_one]
  have right : (L.Y 1).val = L.mid-L.step := by
    rw [back,show Fin.natAdd 6 (1 : Fin 2) = (7 : Fin 8) by rfl,L.dyad.2,
      mul_neg_one,sub_eq_add_neg]
  rw [shortPair,← left,← right]
  ext y
  rw [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hy
    obtain ⟨i,hi⟩ := L.Y.surjective ⟨y,hy⟩
    have hv : (L.Y i).val = y := congrArg Subtype.val hi
    fin_cases i
    · exact Or.inl hv.symm
    · exact Or.inr hv.symm
  · rintro (rfl | rfl)
    · exact (L.Y 0).property
    · exact (L.Y 1).property

end Orders

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
