module

public import Cyc22PaleyBandEightTieMasks
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.SDiff

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

/-- Union of the punctured-level and exceptional cross families. -/
@[expose] def notCentered : Finset Masks := levelFamily ∪ crossFamily

/-- Tied positive masks remaining after the two offset families are removed. -/
@[expose] def centerPart (q : C22ProjectiveRoot) := tied q \ notCentered

attribute [local irreducible] levelFamily crossFamily notCentered

private theorem offset_member {T : Masks} :
    T ∈ notCentered ↔ (∃ p, levelMask p = T) ∨ ∃ p, crossMask p = T := by
  simp only [notCentered,Finset.mem_union,levelFamily,crossFamily,
    mem_image_univ_iff_mem_range,Set.mem_range]

theorem radius_code {x : F} (hx : x ≠ 0) : ∃ u : UnitKey, u.val = x :=
  ⟨⟨x,Finset.mem_erase.mpr ⟨hx,Finset.mem_univ _⟩⟩,rfl⟩

theorem ordinary_tag {K : Keys} {s u v : F} (hs : s ≠ 0) (d : Opposed u v)
    (hk : OffsetRow s K u v) (y z : F) (b : Bool) :
    original y z b K u v ∈ notCentered := by
  obtain ⟨t,rfl⟩ := radius_code hs
  obtain ⟨x,rfl⟩ := radius_code d.pos
  rw [offset_member]
  rcases hk with rfl|⟨rfl,rfl⟩
  · let l : Other x := ⟨v,mem_layer5.mpr d.opp⟩
    exact .inl ⟨((y,z),b,t,⟨x,l⟩),rfl⟩
  · exact .inr ⟨((y,z),b,t,x),rfl⟩

theorem offset_range (q : C22ProjectiveRoot) {T : Masks} :
    T ∈ notCentered ↔ ∃ y b K H N, T = labels y b false K H N ∧
      Tableau K H N ∧ Circuit q K H N ∧ (∑ k ∈ K, k) ≠ 0 := by
  constructor
  · intro ht
    rcases offset_member.mp ht with h|h
    · obtain ⟨⟨⟨y,z⟩,b,s,u,v⟩,rfl⟩ := h
      exact ⟨y,b,removeFifth (-s.val),move z (holes u.val v.val),
        move z (removeFifth v.val),rfl,(literal_offset q _ _ _).mpr
          ⟨s.val,z,u.val,v.val,unit_key s,other_ok v,rfl,rfl,.inl rfl⟩⟩
    · obtain ⟨⟨⟨y,z⟩,b,s,u⟩,rfl⟩ := h
      exact ⟨y,b,exceptional s.val,move z (holes u.val (-u.val)),
        move z (removeFifth (-u.val)),rfl,(literal_offset q _ _ _).mpr
          ⟨s.val,z,u.val,-u.val,unit_key s,opposite_self (unit_key u),rfl,rfl,
            .inr ⟨rfl,rfl⟩⟩⟩
  · rintro ⟨y,b,K,H,N,rfl,d,g,hn⟩
    obtain ⟨s,z,u,v,hs,hd,rfl,rfl,hk⟩ := tie_offset_necessary d g hn
    exact ordinary_tag hs hd hk y z b

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
