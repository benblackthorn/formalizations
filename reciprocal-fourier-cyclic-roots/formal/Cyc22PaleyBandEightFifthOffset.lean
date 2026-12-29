module

public import Cyc22PaleyBandEightFifthInjection
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

/-- Image of the offset parameters in the seven-five masks. -/
@[expose] def off : Finset Masks := Finset.univ.image offsetMask

/-- Direct seven-five masks outside the offset family. -/
@[expose] def centered (q : C22ProjectiveRoot) := direct q \ off

private theorem off_mem {T : Masks} : T ∈ off ↔ ∃ p, offsetMask p = T := by
  simp only [off,Finset.mem_image,Finset.mem_univ,true_and]

theorem off_subset (q : C22ProjectiveRoot) : off ⊆ direct q := by
  intro T
  rw [off_mem]
  rintro ⟨p,rfl⟩
  obtain ⟨y,b,c,K,H,N,he,s,g,_⟩ := offset_data q p
  rw [he]
  exact s.realize g y b c

theorem off_iff {T : Masks} (q : C22ProjectiveRoot) :
    T ∈ off ↔ ∃ y b c K H N, T = labels y b c K H N ∧
      Sides K H N ∧ Circuit q K H N ∧ (∑ k ∈ K, k) ≠ 0 := by
  rw [off_mem]
  constructor
  · rintro ⟨p,rfl⟩
    exact offset_data q p
  · rintro ⟨y,b,c,K,H,N,rfl,s,g,hz⟩
    exact offset_of_conditions s g hz y b c

theorem centered_iff {T : Masks} {q : C22ProjectiveRoot} :
    T ∈ centered q ↔ ∃ y b c K H N, T = labels y b c K H N ∧
      Sides K H N ∧ Circuit q K H N ∧ (∑ k ∈ K, k) = 0 := by
  rw [centered,Finset.mem_sdiff,entered,off_iff q]
  constructor
  · rintro ⟨⟨y,b,c,K,H,N,he,s,g⟩,ho⟩
    refine ⟨y,b,c,K,H,N,he,s,g,?_⟩
    by_contra h
    exact ho ⟨y,b,c,K,H,N,he,s,g,h⟩
  · rintro ⟨y,b,c,K,H,N,he,s,g,hz⟩
    refine ⟨⟨y,b,c,K,H,N,he,s,g⟩,?_⟩
    rintro ⟨x,d,f,L,I,J,hf,t,_,hl⟩
    have hk := (names_inj s t (he.symm.trans hf)).2.2.2.1
    exact hl (hk ▸ hz)

theorem off_card (q : C22ProjectiveRoot) : off.card = 96800 := by
  rw [off,Finset.card_image_of_injective _ (offset_inj q),Finset.card_univ,offset_card]

theorem split_direct (q : C22ProjectiveRoot) :
    (direct q).card = 96800 + (centered q).card := by
  rw [← off_card q,centered,add_comm]
  exact (Finset.card_sdiff_add_card_eq_card (off_subset q)).symm

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
