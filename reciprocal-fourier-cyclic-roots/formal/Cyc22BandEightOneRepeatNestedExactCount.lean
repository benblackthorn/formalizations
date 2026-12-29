module

import Cyc22PaleyFourRadius
import Cyc22BandEightOneRepeatDisjointExactCount
public import Cyc22BandEightOneRepeatMountInjective
public import Cyc22BandEightOneRepeatMountRestore
public import Cyc22BandEightOneRepeatNestedRestored
public import Cyc22BandEightOneRepeatNestedIntegerTable

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming fourRay → halfGapRep

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open AdjFold.Twelve (opp opp_ne)
open AdjFold.Twelve.DoubleIndex (slices)

/-- The normalized chart equivalence is the sole mathematical source
obligation for this native receiver. -/
@[expose] def NestedAnalyticClassification : Prop :=
  ∀ A : OneRepeatNormalizedChart, A ∈ nestedIntegerZeroTable ↔
    A ∈ nestedOneRepeatCharts ∧ A.nestedIntegerZero

/-- Both independent normalizing signs preserve the exact nested table.
The four closed lookups compare only the existing 84 chart labels,
not arbitrary masks, determinant evaluations, or the disjoint table. -/
theorem nestedIntegerZeroTable_sign (r c : Bool) (A : OneRepeatNormalizedChart)
    (known : A ∈ nestedIntegerZeroTable) :
    signedNormalizedChart r c A ∈ nestedIntegerZeroTable := by
  have lookup : ∀ B : ↥nestedIntegerZeroTable, ∃ D : ↥nestedIntegerZeroTable,
      D.val.Z = B.val.Z.image (applyKeySign r) ∧ D.val.h = applyKeySign c B.val.h ∧
        D.val.H = B.val.H.image (applyKeySign c) := by
    cases r <;> cases c <;> decide +kernel
  obtain ⟨D,hZ,ht,hH⟩ := lookup ⟨A,known⟩
  unfold signedNormalizedChart
  change D.val.Z = A.Z.image (applyKeySign r) at hZ
  change D.val.h = applyKeySign c A.h at ht
  change D.val.H = A.H.image (applyKeySign c) at hH
  rw [← hZ,← ht,← hH]
  exact D.property

/-- Exact finite shape readback needed for injection and physical filters.
Unlike the disjoint table, each short endpoint is in the major row layer. -/
theorem nestedIntegerZeroTable_mount_geometry (A : OneRepeatNormalizedChart)
    (known : A ∈ nestedIntegerZeroTable) :
    MountChartGeometry A ∧ (A.Zᶜ ∩ ({-1,1} : Finset K)).card=2 := by
  have e : nestedIntegerZeroTable.filter (fun B =>
      MountChartGeometry B ∧ (B.Zᶜ ∩ ({-1,1} : Finset K)).card=2) =
      nestedIntegerZeroTable := by decide +kernel
  have read : A ∈ nestedIntegerZeroTable.filter (fun B =>
      MountChartGeometry B ∧ (B.Zᶜ ∩ ({-1,1} : Finset K)).card=2) := e.symm ▸ known
  exact (Finset.mem_filter.mp read).2

/-- Ordered original (6,5) positive squares at width eight, with
exactly two repeated row keys and exactly one repeated column key. -/
@[expose] noncomputable def directedNestedOneRepeat (q : C22ProjectiveRoot) :
    Finset (Shore × Shore) := by
  classical
  exact (positiveSites q 8 8).filter fun P =>
    P.1.card = 8 ∧ P.2.card = 8 ∧ doubles P.1 = 2 ∧ doubles P.2 = 1 ∧
      ∃ α β : Fin 2, (keys P.1 α).card = 6 ∧ (keys P.2 β).card = 5

attribute [local irreducible] nestedIntegerZeroTable directedNestedOneRepeat

theorem directedNestedOneRepeat_subset_mount (q : C22ProjectiveRoot)
    (classify : NestedAnalyticClassification) :
    directedNestedOneRepeat q ⊆ (nestedIntegerZeroTable.product
      (Finset.univ : Finset OneRepeatMountParameters)).image mountOneRepeatChart := by
  classical
  rintro ⟨U,V⟩ hUV
  unfold directedNestedOneRepeat at hUV
  obtain ⟨pos,hU,hV,dU,dV,α,β,mU,mV⟩ := Finset.mem_filter.mp hUV
  have k : (keys V β ∩ keys V (opp β)).card=1 := by
    rw [oriented_keys_overlap,dV]
  obtain ⟨h,hh⟩ := Finset.card_eq_one.mp k
  let L := nativeLabels U V α β hU hV mU mV h hh
  exact L.in_mounted_chart_image_of hh nestedIntegerZeroTable
    ((classify _).mpr ⟨L.positive_nested_chart_mem q pos hh mU dU,
      L.positive_nested_integer_zero q pos hh mU dU⟩)
    nestedIntegerZeroTable_sign

/-- Exact analytic integer seeds, evaluated at q after mounting. -/
theorem mountNested_positive_both (q : C22ProjectiveRoot)
    (classify : NestedAnalyticClassification)
    (A : OneRepeatNormalizedChart) (known : A ∈ nestedIntegerZeroTable)
    (α β : Fin 2) (δ c : K) (b d : Fin 5) :
    mountOneRepeatChart (A,α,β,δ,c,b,d) ∈ positiveSites q 8 8 ∧
      (mountOneRepeatChart (A,α,β,δ,c,b,d)).swap ∈ positiveSites q 8 8 := by
  unfold mountOneRepeatChart
  simp only [Prod.swap,mount_column_eq_restored]
  obtain ⟨domain, seed⟩ := (classify A).mp known
  exact oneRepeatNested_restored_positive_of_integer_seed q A domain seed α β δ
    (halfGapRep b) c (halfGapRep d) (halfGap_nonzero b) (halfGap_nonzero d)

private theorem mountNested_directed (q : C22ProjectiveRoot)
    (classify : NestedAnalyticClassification)
    (A : OneRepeatNormalizedChart) (accepted : A ∈ nestedIntegerZeroTable)
    (α β : Fin 2) (δ c : K) (b d : Fin 5) :
    mountOneRepeatChart (A,α,β,δ,c,b,d) ∈ directedNestedOneRepeat q := by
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
    exact (nestedIntegerZeroTable_mount_geometry A accepted).1.1
  have y2 : Y.card = 2 := by
    change (({-1,1} : Finset K).image (mountRepeatAffine δ b)).card = _
    rw [Finset.card_image_of_injective _ (mountAffine_injective δ b)]
    decide
  have c5 : C.card = 5 := by
    change (A.C.image (mountRepeatAffine c d)).card = _
    rw [Finset.card_image_of_injective _ (mountAffine_injective c d)]
    exact (nestedIntegerZeroTable_mount_geometry A accepted).1.2.1
  have n3 : N.card = 3 := by
    change (A.N.image (mountRepeatAffine c d)).card = _
    rw [Finset.card_image_of_injective _ (mountAffine_injective c d)]
    exact (nestedIntegerZeroTable_mount_geometry A accepted).1.2.2.1
  have u8 : U.card = 8 := by
    rw [show U = mountRepeatLayers α X Y from rfl,layers_width,x6,y2]
  have v8 : V.card = 8 := by
    rw [show V = mountRepeatLayers β C N from rfl,layers_width,c5,n3]
  have u2 : doubles U = 2 := by
    rw [← oriented_keys_overlap U α,x,y]
    change ((A.Zᶜ).image (mountRepeatAffine δ b) ∩
      ({-1,1} : Finset K).image (mountRepeatAffine δ b)).card = _
    rw [← Finset.image_inter _ _ (mountAffine_injective δ b),
      Finset.card_image_of_injective _ (mountAffine_injective δ b)]
    exact (nestedIntegerZeroTable_mount_geometry A accepted).2
  have v1 : doubles V = 1 := by
    rw [← oriented_keys_overlap V β,co,n]
    change (A.C.image (mountRepeatAffine c d) ∩ A.N.image (mountRepeatAffine c d)).card = _
    rw [← Finset.image_inter _ _ (mountAffine_injective c d),
      (nestedIntegerZeroTable_mount_geometry A accepted).1.2.2.2.1,
      Finset.image_singleton,Finset.card_singleton]
  change (U,V) ∈ directedNestedOneRepeat q
  unfold directedNestedOneRepeat
  refine Finset.mem_filter.mpr ⟨(mountNested_positive_both q classify A accepted α β δ c b d).1,
    u8,v8,u2,v1,α,β,?_,?_⟩
  · rw [x,x6]
  · rw [co,c5]

/-- Both exact seed sufficiency and original-label necessity are used.
The two sets consist of ordered physical pairs, not orbit representatives. -/
theorem directedNestedOneRepeat_eq_mount_image (q : C22ProjectiveRoot)
    (classify : NestedAnalyticClassification) :
    directedNestedOneRepeat q = (nestedIntegerZeroTable.product
      (Finset.univ : Finset OneRepeatMountParameters)).image mountOneRepeatChart := by
  classical
  apply Finset.Subset.antisymm (directedNestedOneRepeat_subset_mount q classify)
  intro T hT
  obtain ⟨⟨A,α,β,δ,c,b,d⟩,mem,rfl⟩ := Finset.mem_image.mp hT
  exact mountNested_directed q classify A (Finset.mem_product.mp mem).1 α β δ c b d

/-- Exact count for the original ordered (6,5) nested overlap-two one-repeat
branch. This is not a count of isolated solutions or their signed loss. -/
theorem directedNestedOneRepeat_card (q : C22ProjectiveRoot)
    (classify : NestedAnalyticClassification) :
    (directedNestedOneRepeat q).card = 1016400 := by
  rw [directedNestedOneRepeat_eq_mount_image q classify,Finset.card_image_of_injOn
    (mountOneRepeatChart_injOn_of nestedIntegerZeroTable
      (fun A h => (nestedIntegerZeroTable_mount_geometry A h).1))]
  rw [Finset.product_eq_sprod,Finset.card_product,nestedIntegerZeroTable_card,Finset.card_univ]
  norm_num [OneRepeatMountParameters,Fintype.card_prod,ZMod.card]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
