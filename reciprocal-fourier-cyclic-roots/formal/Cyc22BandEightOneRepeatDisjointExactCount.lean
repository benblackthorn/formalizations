module

import Cyc22PaleyFourRadius
public import Cyc22BandEightOneRepeatMountInjective
public import Cyc22BandEightOneRepeatDisjointUpperCount
public import Cyc22BandEightOneRepeatCentralRestored

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming fourRay → halfGapRep

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming parity_cases → bits

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open AdjFold.Twelve (opp opp_ne)
open AdjFold.Twelve.DoubleIndex (slices)

theorem halfGap_nonzero (b : Fin 5) : halfGapRep b ≠ 0 :=
  (by decide : ∀ i : Fin 5, halfGapRep i ≠ 0) b

theorem mount_column_eq_restored (C N : Finset K) (β : Fin 2) (c : K) (d : Fin 5) :
    mountRepeatLayers β (C.image (mountRepeatAffine c d)) (N.image (mountRepeatAffine c d)) =
      oneRepeatRestoredColumn C N β c (halfGapRep d) := by
  simpa [oneRepeatRestoredColumn,mountRepeatAffine,slices,opp_ne β] using!
    original_layers (oneRepeatRestoredColumn C N β c (halfGapRep d)) β

/-- Every modularly retained chart has its own independent exact seed
certificate at the original q. This uses no converse of the modular test. -/
theorem mountAccepted_positive_both (q : C22ProjectiveRoot)
    (A : OneRepeatNormalizedChart) (accepted : A ∈ normalizedOneRepeatAccepted)
    (α β : Fin 2) (δ c : K) (b d : Fin 5) :
    mountOneRepeatChart (A,α,β,δ,c,b,d) ∈ positiveSites q 8 8 ∧
      (mountOneRepeatChart (A,α,β,δ,c,b,d)).swap ∈ positiveSites q 8 8 := by
  rcases normalized_accepted_shape A accepted with central | B3
  · have named := Finset.mem_filter.mpr ⟨accepted,central⟩
    rw [← oneRepeatCentral_literal_chart_read] at named
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp named
    unfold mountOneRepeatChart
    simp only [Prod.swap,mount_column_eq_restored]
    exact oneRepeatCentral_restored_positive q i j α β δ (halfGapRep b) c (halfGapRep d)
      (halfGap_nonzero b) (halfGap_nonzero d)
  · have literal :
        (Finset.univ : Finset (Fin 2)).image
          (fun t => (⟨oneRepeatB3Z,oneRepeatB3h t,oneRepeatB3H t⟩ :
            OneRepeatNormalizedChart)) = normalizedOneRepeatB3 := by decide
    rw [← literal] at B3
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp B3
    unfold mountOneRepeatChart
    simp only [Prod.swap,mount_column_eq_restored]
    simpa only [oneRepeatRestoredRow,oneRepeatRestoredColumn,oneRepeatB3Row,oneRepeatB3Column,
      OneRepeatNormalizedChart.N,OneRepeatNormalizedChart.C,normalizedEndpoints_read,
      oneRepeatB3N,oneRepeatB3C] using
      oneRepeatB3_restored_positive q i α β δ (halfGapRep b) c (halfGapRep d)
        (halfGap_nonzero b) (halfGap_nonzero d)

private theorem row_charts_disjoint {A : OneRepeatNormalizedChart}
    (accepted : A ∈ normalizedOneRepeatAccepted) :
    A.Zᶜ ∩ ({-1,1} : Finset K) = ∅ := by
  have readback :
      normalizedOneRepeatAccepted.filter (fun B => B.Zᶜ ∩ ({-1,1} : Finset K) = ∅) =
        normalizedOneRepeatAccepted := by decide
  have h : A ∈ normalizedOneRepeatAccepted.filter
      (fun B => B.Zᶜ ∩ ({-1,1} : Finset K) = ∅) := readback.symm ▸ accepted
  exact (Finset.mem_filter.mp h).2

theorem layers_width (α : Fin 2) (X Y : Finset K) :
    (mountRepeatLayers α X Y).card = X.card + Y.card := by
  let U := mountRepeatLayers α X Y
  have total : (keys U 0).card + (keys U 1).card = U.card := by rw [key_total]
  have x : keys U α = X := mountLayers_major_read α X Y
  have y : keys U (opp α) = Y := mountLayers_minor_read α X Y
  rcases bits α with rfl | rfl
  · rw [show opp (0 : Fin 2) = 1 by decide] at y
    rw [x,y] at total
    exact total.symm
  · rw [show opp (1 : Fin 2) = 0 by decide] at y
    rw [x,y,Nat.add_comm] at total
    exact total.symm

private theorem mountAccepted_directed (q : C22ProjectiveRoot)
    (A : OneRepeatNormalizedChart) (accepted : A ∈ normalizedOneRepeatAccepted)
    (α β : Fin 2) (δ c : K) (b d : Fin 5) :
    mountOneRepeatChart (A,α,β,δ,c,b,d) ∈ directedDisjointOneRepeat q := by
  classical
  let X := (A.Zᶜ).image (mountRepeatAffine δ b)
  let Y := ({-1,1} : Finset K).image (mountRepeatAffine δ b)
  let C := A.C.image (mountRepeatAffine c d)
  let N := A.N.image (mountRepeatAffine c d)
  let U := mountRepeatLayers α X Y
  let V := mountRepeatLayers β C N
  have x : keys U α = X := mountLayers_major_read α X Y
  have y : keys U (opp α) = Y := mountLayers_minor_read α X Y
  have co : keys V β = C := mountLayers_major_read β C N
  have n : keys V (opp β) = N := mountLayers_minor_read β C N
  have x6 : X.card = 6 := by
    change ((A.Zᶜ).image (mountRepeatAffine δ b)).card = _
    rw [Finset.card_image_of_injective _ (mountAffine_injective δ b)]
    exact (chart_geometry accepted).1
  have y2 : Y.card = 2 := by
    change (({-1,1} : Finset K).image (mountRepeatAffine δ b)).card = _
    rw [Finset.card_image_of_injective _ (mountAffine_injective δ b)]
    decide
  have c5 : C.card = 5 := by
    change (A.C.image (mountRepeatAffine c d)).card = _
    rw [Finset.card_image_of_injective _ (mountAffine_injective c d)]
    exact (chart_geometry accepted).2.1
  have n3 : N.card = 3 := by
    change (A.N.image (mountRepeatAffine c d)).card = _
    rw [Finset.card_image_of_injective _ (mountAffine_injective c d)]
    exact (chart_geometry accepted).2.2.1
  have u8 : U.card = 8 := by
    rw [show U = mountRepeatLayers α X Y from rfl,layers_width,x6,y2]
  have v8 : V.card = 8 := by
    rw [show V = mountRepeatLayers β C N from rfl,layers_width,c5,n3]
  have u0 : doubles U = 0 := by
    rw [← oriented_keys_overlap U α,x,y]
    change ((A.Zᶜ).image (mountRepeatAffine δ b) ∩
      ({-1,1} : Finset K).image (mountRepeatAffine δ b)).card = _
    rw [← Finset.image_inter _ _ (mountAffine_injective δ b),row_charts_disjoint accepted]
    simp
  have v1 : doubles V = 1 := by
    rw [← oriented_keys_overlap V β,co,n]
    change (A.C.image (mountRepeatAffine c d) ∩ A.N.image (mountRepeatAffine c d)).card = _
    rw [← Finset.image_inter _ _ (mountAffine_injective c d),
      (chart_geometry accepted).2.2.2.1,Finset.image_singleton,Finset.card_singleton]
  change (U,V) ∈ directedDisjointOneRepeat q
  unfold directedDisjointOneRepeat
  refine Finset.mem_filter.mpr ⟨(mountAccepted_positive_both q A accepted α β δ c b d).1,
    u8,v8,u0,v1,α,β,?_,?_⟩
  · rw [x,x6]
  · rw [co,c5]

/-- Both exact seed sufficiency and original-label necessity are used.
The two sets consist of ordered physical pairs, not orbit representatives. -/
theorem directedDisjointOneRepeat_eq_mount_image (q : C22ProjectiveRoot) :
    directedDisjointOneRepeat q = (normalizedOneRepeatAccepted.product
      (Finset.univ : Finset OneRepeatMountParameters)).image mountOneRepeatChart := by
  classical
  apply Finset.Subset.antisymm (directedDisjointOneRepeat_subset_mount q)
  intro T hT
  obtain ⟨⟨A,α,β,δ,c,b,d⟩,mem,rfl⟩ := Finset.mem_image.mp hT
  exact mountAccepted_directed q A (Finset.mem_product.mp mem).1 α β δ c b d

/-- Exact count for the original ordered (6,5) disjoint-row one-repeat
branch. This is not a count of isolated solutions or their signed loss. -/
theorem directedDisjointOneRepeat_card (q : C22ProjectiveRoot) :
    (directedDisjointOneRepeat q).card = 314600 := by
  rw [directedDisjointOneRepeat_eq_mount_image,Finset.card_image_of_injOn
    mountOneRepeatChart_injOn]
  rw [Finset.product_eq_sprod,Finset.card_product,
    show normalizedOneRepeatAccepted.card = 26 by decide,Finset.card_univ]
  norm_num [OneRepeatMountParameters,Fintype.card_prod,ZMod.card]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
