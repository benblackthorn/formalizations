module

public import Cyc22DigitsLabelCentralFlatQuadFan0
public import Cyc22DigitsLabelCentralFlatQuadFan1
public import Cyc22DigitsLabelCentralFlatQuadFan2
public import Cyc22DigitsLabelCentralFlatQuadFan3

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

theorem spoke_cover (i : Fin 4) :
    (origin (cloud i)).card < 4 ∧ (∀ u, beamTest i u) ∧ ∀ u v, spanTest i u v := by
  fin_cases i
  · exact ⟨origin0,beams0,fans0⟩
  · exact ⟨origin1,beams1,fans1⟩
  · exact ⟨origin2,beams2,fans2⟩
  exact ⟨origin3,beams3,fans3⟩

theorem preimage_keys (r : F) (ha : a ≠ 0) (T : Keys) :
    ∃ S : Keys, S.card = T.card ∧ changeKeys r a S = T := by
  refine ⟨T.image (changeEquiv r ha).symm,
    Finset.card_image_of_injective _ (changeEquiv r ha).symm.injective,?_⟩
  rw [changeKeys,Finset.image_image]
  have hh : (changeKey r a) ∘ (changeEquiv r ha).symm = id := by
    funext x
    exact (changeEquiv r ha).apply_symm_apply x
  rw [hh,Finset.image_id]

/-- All four omissions, including coincident minority labels, are
in the same linear plane; retaining four keys forces equality. -/
theorem cover_cloud (i : Fin 4) (ha : a ≠ 0) (ht : T.card = 4)
    (p : Quiet4 q d (shift4 r a (cloud i)) T z) (h₀ : total4 z = 0) :
    ∃ k, positions (shift4 r a (pocket i k)) = T := by
  obtain ⟨S,hS,hs⟩ := preimage_keys r ha T
  rw [ht] at hS
  have hxy (x : F) (hx : x ∈ S) : act (embed3 (slit (cloud i) x)) z.2 = 0 := by
    apply plane_cut ha p h₀
    rw [← hs,change_mem r ha]
    exact hx
  obtain ⟨ho,hb,hf⟩ := spoke_cover i
  obtain ⟨u,hu,v,hv,hlt,hx⟩ := two_rays i hS ho hb
  have he : S ⊆ sheet (cloud i) u v := fun x hx =>
    sheet_mem.mpr (integer_plane (tail_live p.ne h₀) (hxy u hu) (hxy v hv) (hxy x hx))
  rcases hf u v hlt hx with hsmall|⟨k,hk⟩
  · have := Finset.card_le_card he
    omega
  rw [hk] at he
  have ht' := Finset.eq_of_subset_of_card_le he (by rw [four_sites (tickets i k).1,hS])
  exact ⟨k,by rw [shift_sites,← ht',hs]⟩

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
