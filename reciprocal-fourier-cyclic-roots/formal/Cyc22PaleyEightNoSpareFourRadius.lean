module

public import Cyc22BandEightSkewNecessaryMasks
public import Cyc22PaleyEightNoSpareFourExistence

import Mathlib.Data.ZMod.Basic

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  renaming canonicalSkewStep_nonzero → ray_ne

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  renaming canonicalSkewStep → cutRay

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

namespace FourCut

theorem ray_value (i : Fin 5) : (cutRay i).val = i.val+1 := by
  rw [cutRay,ZMod.val_natCast,Nat.mod_eq_of_lt (show i.val+1 < 11 by omega)]

theorem half {t : F} (h : t ≠ 0) (v : t.val ≤ 5) : ∃ i, cutRay i = t := by
  have p : 0 < t.val := by
    apply Nat.pos_of_ne_zero
    intro z
    exact h ((ZMod.natCast_zmod_val t).symm.trans (by rw [z,Nat.cast_zero]))
  let i : Fin 5 := ⟨t.val-1,by omega⟩
  exact ⟨i,by rw [cutRay,show i.val+1=t.val by dsimp only [i]; omega,ZMod.natCast_zmod_val]⟩

theorem representative {t : F} (h : t ≠ 0) : ∃ i, cutRay i = t ∨ cutRay i = -t := by
  by_cases a : t.val ≤ 5
  · obtain ⟨i,e⟩ := half h a
    exact ⟨i,Or.inl e⟩
  let : NeZero t := ⟨h⟩
  obtain ⟨i,e⟩ := half (neg_ne_zero.mpr h)
    (by rw [ZMod.val_neg_of_ne_zero t]; omega)
  exact ⟨i,Or.inr e⟩

theorem ray_unique {i j : Fin 5} (h : marks (cutRay i) = marks (cutRay j)) : i = j := by
  have v : cutRay i ∈ marks (cutRay j) := by rw [← h]; exact Finset.mem_insert_self _ _
  simp only [marks,BandEight.SevenSix.dyad,Finset.mem_insert,Finset.mem_singleton] at v
  rcases v with r | r
  · have k := congrArg ZMod.val r
    rw [ray_value,ray_value] at k
    exact Fin.ext (by omega)
  let : NeZero (cutRay j) := ⟨ray_ne j⟩
  have k := congrArg ZMod.val r
  rw [ray_value,ZMod.val_neg_of_ne_zero,ray_value] at k
  omega

theorem ray_cover {t : F} (h : t ≠ 0) :
    ∃ i, holes t = holes (cutRay i) ∧ marks t = marks (cutRay i) := by
  obtain ⟨i,r | r⟩ := representative h
  · exact ⟨i,by rw [r],by rw [r]⟩
  refine ⟨i,?_,?_⟩
  · rw [r]
    ext x
    rw [hole_poly,hole_poly,show (-t)^2=t^2 by ring,show (-t)^4=t^4 by ring]
  rw [r]
  ext x
  simp only [marks,BandEight.SevenSix.dyad,Finset.mem_insert,Finset.mem_singleton,neg_neg,or_comm]

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
