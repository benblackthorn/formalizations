module

public import Cyc22DigitsLabelCentralFlatQuadMirrorSlit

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

variable {u k : F} {τ : ℂ} {b c : Bool} {U V : Shore} {N : Keys}

theorem order_four {x : F} (hS : T.card = 4) (hu : u ∈ T) (hv : v ∈ T) (hx : x ∈ T)
    (hh : br (slit y u) (slit y v) (slit y x) ≠ 0) :
    ∃ o, Separated (o,![u,v,x]) ∧ positions (o,![u,v,x]) = T := by
  have hu₁ : u ≠ v := fun e => hh (by rw [e]; unfold br; ring)
  have hu₂ : u ≠ x := fun e => hh (by rw [e]; unfold br; ring)
  have hv₂ : v ≠ x := fun e => hh (by rw [e]; unfold br; ring)
  have hC : Clean ![u,v,x] := ⟨hu₁,hu₂,hv₂⟩
  obtain ⟨o,ho,hn⟩ := escape4 (D := Sites ![u,v,x]) hS (by rw [three_keys hC]; decide)
  have ht : Separated (o,![u,v,x]) := ⟨hn,hC⟩
  refine ⟨o,ht,Finset.eq_of_subset_of_card_le ?_ (by rw [four_sites ht,hS])⟩
  intro r hr
  simp only [positions,Sites,Finset.mem_insert,Finset.mem_singleton] at hr
  change r = o ∨ r = u ∨ r = v ∨ r = x at hr
  rcases hr with e|e|e|e
  · exact e.symm ▸ ho
  · exact e.symm ▸ hu
  · exact e.symm ▸ hv
  exact e.symm ▸ hx

/-- Rotate the actual omission order before solving. The physical
rank, not a transported null vector, supplies the reordered word. -/
theorem void_three (ha : a ≠ 0) (hn : h ≠ k) (hy : Separated y) (hS : T.card = 4)
    (hp : (pairedRow b (positions (shift4 r a y)) (changeKeys r a T),pinR c h k) ∈
      sectorMasks q 6)
    (hu : u ∈ T) (hv : v ∈ T) {x : F} (hx : x ∈ T) :
    br (slit y u) (slit y v) (slit y x) = 0 := by
  by_contra hh
  obtain ⟨o,ho,he⟩ := order_four hS hu hv hx hh
  have he' := (shift_sites r a (o,![u,v,x])).trans (congrArg (changeKeys r a) he)
  rw [← he'] at hp
  obtain ⟨z,τ,hw⟩ := (void_gate q b c hn (four_sites (shift_clean r ha hy))
    (shift_clean r ha ho)).mp hp
  have hd := void_plane (y := y) (r := r) ha hn ho hw
  have e₀ : ((o,![u,v,x]) : Quartet).2 0 = u := rfl
  have e₁ : ((o,![u,v,x]) : Quartet).2 1 = v := rfl
  have e₂ : ((o,![u,v,x]) : Quartet).2 2 = x := rfl
  rw [e₀,e₁,e₂] at hd
  exact hh hd

theorem void_cover (i : Fin 4) (ha : a ≠ 0) (hne : h ≠ k) (ht : T.card = 4)
    (hp : (pairedRow b (positions (shift4 r a (cloud i))) T,pinR c h k) ∈ sectorMasks q 6) :
    ∃ j, positions (shift4 r a (pocket i j)) = T := by
  obtain ⟨S,hS,hs⟩ := preimage_keys r ha T
  rw [ht] at hS
  rw [← hs] at hp
  obtain ⟨ho,hb,hf⟩ := spoke_cover i
  obtain ⟨u,hu,v,hv,hlt,hx⟩ := two_rays i hS ho hb
  have he : S ⊆ sheet (cloud i) u v := fun x h =>
    sheet_mem.mpr (void_three ha hne (cloud_clean i) hS hp hu hv h)
  rcases hf u v hlt hx with hsmall|⟨j,hj⟩
  · have := Finset.card_le_card he
    omega
  rw [hj] at he
  have ht' := Finset.eq_of_subset_of_card_le he (by rw [four_sites (tickets i j).1,hS])
  exact ⟨j,by rw [shift_sites,← ht',hs]⟩

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
