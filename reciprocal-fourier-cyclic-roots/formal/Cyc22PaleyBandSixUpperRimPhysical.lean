module

public import Cyc22PaleyBandSixUpperRimCrest
public import Cyc22PaleyBandSixUpperTiePhysical
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Prod

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Rim

attribute [local irreducible] evenPairs Skew.family Residues.family

open Tied

variable {q : C22ProjectiveRoot} {U V : Shore}

/-- The three families refer to original directed masks, without
an identification of sign placements or of opposite shores. -/
@[expose] def selected := evenPairs ∪ (Skew.family ∪ Residues.family)

theorem physical_pair (q : C22ProjectiveRoot) (U V : Shore) :
    (U,V) ∈ live q ∧ majority U = 5 ∧ majority V = 4 ↔ (U,V) ∈ selected := by
  rw [selected,Finset.mem_union,Finset.mem_union]
  constructor
  · rintro ⟨h,hu,hv⟩
    rcases classify h hu hv with hr|⟨z,k,i,r,t,M,P,a,b,c,d,A,B,f,g,hU,hV,w⟩
    · exact .inr (.inr hr)
    rw [hU,hV]
    rcases choices w with hx|⟨hp,l,hl,hx⟩
    · exact .inl (even_entry z k i r t w hx)
    · rw [hp]
      exact .inr (.inl (skew_entry z k i r t w.rows hl hx))
  · rintro (he|hs|hr)
    · obtain ⟨p,v,_⟩ := even_read q he
      refine ⟨p,?_,v⟩
      rw [evenPairs,Finset.mem_product,Finset.mem_image] at he
      obtain ⟨⟨u,_,rfl⟩,_⟩ := he
      exact (crown_data u).2
    · refine ⟨Skew.member q hs,?_⟩
      rw [Skew.family,Finset.mem_product,Finset.mem_image,Finset.mem_image] at hs
      obtain ⟨⟨u,_,rfl⟩,v,_,rfl⟩ := hs
      exact ⟨(Skew.tilt_data u).2,(Skew.paired_data v).2.1⟩
    · rw [Residues.family,Finset.mem_product,Finset.mem_image,Finset.mem_image] at hr
      obtain ⟨⟨u,_,rfl⟩,v,_,rfl⟩ := hr
      exact ⟨Residues.residue_positive q u v,(Residues.row_data u).2.1,
        (Residues.col_data v).2.1⟩

theorem no_residual (q : C22ProjectiveRoot) : Balanced.remaining q = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨U,V⟩ h
  have hp := (physical_pair q U V).mp (Tied.only_four h)
  rw [Balanced.remaining,Finset.mem_sdiff,Cubic.remaining,Finset.mem_sdiff,
    Residues.remaining,Finset.mem_sdiff,Skew.afterSkew,Finset.mem_sdiff,
    outside,Finset.mem_sdiff] at h
  obtain ⟨⟨⟨⟨⟨_,ha⟩,hs⟩,hr⟩,_⟩,_⟩ := h
  rw [selected,Finset.mem_union,Finset.mem_union] at hp
  rw [accounted,Finset.mem_union,Finset.mem_union] at ha
  rcases hp with he|he|he
  · exact ha (.inr (.inl he))
  · exact hs he
  · exact hr he

end Rim

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
