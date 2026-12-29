module

public import Cyc22PaleyChannels

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Interleave the two residue words according to the parity of the position. -/
@[expose] def physicalWord (A B : Signal) (i : Fin 22) : ℂ :=
  if c22ActualSiteParity i = 0 then A (c22ActualSiteResidue i) else B (c22ActualSiteResidue i)

theorem physical_even (A B : Signal) : c22ActualCRTParityWord (physicalWord A B) 0 = A := by
  funext x
  simp [c22ActualCRTParityWord,physicalWord,c22ActualSiteAtCRT_parity,c22ActualSiteAtCRT_residue]

theorem physical_odd (A B : Signal) : c22ActualCRTParityWord (physicalWord A B) 1 = B := by
  funext x
  simp [c22ActualCRTParityWord,physicalWord,c22ActualSiteAtCRT_parity,c22ActualSiteAtCRT_residue]

variable {q : C22ProjectiveRoot} {U V : Shore} {A B : Signal}

theorem physical_support
    (v : ChannelsAt q (keys U 0) (keys U 1) (keys V 0) (keys V 1) A B) :
    ∀ i, physicalWord A B i ≠ 0 → i ∈ U := by
  intro i hi
  have hu := site_key i
  rcases parity_cases (c22ActualSiteParity i) with h|h
  · rw [physicalWord,ite_eq_left h] at hi
    rw [h] at hu
    have e := mem_keys.mp (v.left _ hi)
    rwa [hu] at e
  · rw [physicalWord,h,ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at hi
    rw [h] at hu
    have e := mem_keys.mp (v.right _ hi)
    rwa [hu] at e

theorem physical_kills
    (v : ChannelsAt q (keys U 0) (keys U 1) (keys V 0) (keys V 1) A B) :
    ∀ j ∈ V, c22ActualPositiveTransform q (physicalWord A B) j = 0 := by
  intro j hj
  have ht := c22ActualPositiveTransform_crt_channels q (physicalWord A B) (c22ActualSiteResidue j)
  rw [physical_even,physical_odd] at ht
  have hv := site_key j
  rcases parity_cases (c22ActualSiteParity j) with h|h
  · rw [h] at hv
    have hk := mem_keys.mpr (show c22ActualSiteAtCRT 0 (c22ActualSiteResidue j) ∈ V by
      rw [hv]; exact hj)
    rw [← hv]
    exact ht.1.trans (v.plus _ hk)
  · rw [h] at hv
    have hk := mem_keys.mpr (show c22ActualSiteAtCRT 1 (c22ActualSiteResidue j) ∈ V by
      rw [hv]; exact hj)
    rw [← hv]
    exact ht.2.trans (v.minus _ hk)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
