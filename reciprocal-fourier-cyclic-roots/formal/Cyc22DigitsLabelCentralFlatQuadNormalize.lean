module

public import Cyc22DigitsLabelCentralFlatJetDuoFibre
public import Cyc22DigitsLabelCentralFlatQuadCover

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

/-- Keep the approved half of the slopes for symmetric
clouds. Dropping this guard would double the first two fibres. -/
theorem cloud_exists (hy : Y.card = 4) :
    ∃ i : Fin 4, ∃ r a, a ∈ slopes (shapeIndex i) ∧
      positions (shift4 r a (cloud i)) = Y := by
  have hc : Y ∈ plainBank ∪ paletteBank := by rw [exact_cover,space_mem]; exact .inl hy
  rcases Finset.mem_union.mp hc with he|he
  · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp he
    obtain ⟨r,a,ha,h⟩ := class_mem.mp hj
    have hs : (plainSeed j).card = 4 := by
      rw [← h,changeKeys,Finset.card_image_of_injective _ (change_inj r (slope_unit ha))] at hy
      exact hy
    obtain ⟨i,rfl⟩ : ∃ i : Fin 4, shapeIndex i = j := by
      rcases four_seeds j hs with rfl|rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      exact ⟨3,rfl⟩
    exact ⟨i,r,a,ha,by rw [shift_sites,cloud_tag,h]⟩
  obtain ⟨⟨k,d⟩,_,e⟩ := Finset.mem_image.mp he
  change palette k d = Y at e
  rw [← e,palette_size] at hy
  omega

/-- Re-order by going through the same physical B, not by
assuming that one kernel vector uses both tuple orders. -/
theorem reorder_centre {y' : Quartet} (hy : Separated y) (ht : Separated t)
    (hy' : Separated y') (he : positions y' = positions y) (hc : CentreZero q d y t) :
    CentreZero q d y' t := by
  obtain ⟨z,hz,h₀⟩ := hc
  have hw : ChannelsAt q (positions t)ᶜ (positions y') (palette 0 d)ᶜ (palette 0 d)
      (plain4A q 0 d y z) (plain4B q 0 y z) := by
    rw [he]
    exact word_of_quiet 0 hy hz
  refine ⟨_,quiet_of_word (four_sites ht) hy' hw,?_⟩
  rw [← train_center4 q 0 y',placed4_train q 0 hy' hw.right,plain4B,ft_synth,
    train_center4,h₀,mul_zero]

theorem concrete_cover (hy : Separated y) (ht : Separated t) (hc : CentreZero q d y t) :
    ∃ i : Fin 4, ∃ r a, ∃ k : Fin (nCard i), a ∈ slopes (shapeIndex i) ∧
      positions (shift4 r a (cloud i)) = positions y ∧
      positions (shift4 r a (pocket i k)) = positions t := by
  obtain ⟨i,r,a,ha,he⟩ := cloud_exists (four_sites hy)
  have hx := slope_unit ha
  obtain ⟨z,hz,h₀⟩ := reorder_centre hy ht (shift_clean r hx (cloud_clean i)) he hc
  obtain ⟨k,hk⟩ := cover_cloud i hx (four_sites ht) hz h₀
  exact ⟨i,r,a,k,ha,he,hk⟩

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
