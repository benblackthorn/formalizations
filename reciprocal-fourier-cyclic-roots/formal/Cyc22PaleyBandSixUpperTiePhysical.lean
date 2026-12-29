module

public import Cyc22PaleyBandSixUpperTieParent
public import Cyc22PaleyBandSixUpperFourPart
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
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

namespace Tied

attribute [local irreducible] cut children Balanced.family

variable {q : C22ProjectiveRoot} {U V : Shore}

/-- Exact disjoint union on the directed (5,3) masks. In the
converse each witness is inherited from the complex Fourier branch. -/
theorem physical (q : C22ProjectiveRoot) (U V : Shore) :
    (U,V) ∈ live q ∧ majority U = 5 ∧ majority V = 3 ↔
      ((U,V) ∈ children ∧ majority U = 5) ∨ (U,V) ∈ Balanced.family := by
  constructor
  · rintro ⟨h,hu,hv⟩
    obtain ⟨hc,z,l,t,M,m,b,d,hl,hU,hm,hx⟩ := opposites h hu hv
    by_cases hn : m = 0
    · subst m
      obtain ⟨i,hi⟩ := anchored z hl hm hx
      right
      rw [hU,hi,Balanced.family,Finset.mem_product]
      exact ⟨Finset.mem_image.mpr ⟨(z,i,t),Finset.mem_univ _,rfl⟩,hc⟩
    · left
      refine ⟨?_,hu⟩
      rw [hU,children,mem_shadowProduct]
      exact ⟨noncentral z hl t hm hn hx,hc⟩
  · rintro (⟨h,hu⟩|h)
    · exact ⟨child_sub q h,hu,(child_gate h).2.2.1⟩
    · rw [Balanced.family,Finset.mem_product,Finset.mem_image,Finset.mem_image] at h
      obtain ⟨⟨u,_,rfl⟩,v,_,rfl⟩ := h
      exact ⟨Balanced.positive q u v,(Residues.row_data u).2.1,(SixField.row_data v).2.1⟩

theorem only_four (h : (U,V) ∈ Balanced.remaining q) :
    (U,V) ∈ live q ∧ majority U = 5 ∧ majority V = 4 := by
  obtain ⟨hl,hu,hv|hv⟩ := Return.remaining_five h
  · exact ⟨hl,hu,hv⟩
  rw [Balanced.remaining,Finset.mem_sdiff,Cubic.remaining,Finset.mem_sdiff,
    Residues.remaining,Finset.mem_sdiff,Skew.afterSkew,Finset.mem_sdiff,
    outside,Finset.mem_sdiff] at h
  obtain ⟨⟨⟨⟨⟨_,ha⟩,_⟩,_⟩,_⟩,hf⟩ := h
  rcases (physical q U V).mp ⟨hl,hu,hv⟩ with ⟨hc,_⟩|hg
  · rw [accounted,Finset.mem_union] at ha
    exact (ha (.inl hc)).elim
  · exact (hf hg).elim

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
