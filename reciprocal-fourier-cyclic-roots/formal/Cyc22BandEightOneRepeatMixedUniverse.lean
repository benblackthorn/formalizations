module

public import Cyc22BandEightOneRepeatPhysicalChartLabels

import Mathlib.Data.Finset.Powerset

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open scoped BigOperators
open AdjFold.Twelve (opp)
open ZeroRepeat (omittedCols)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Mixed overlap-one row domain. Exactly one short endpoint is in Z,
in contrast to both in the disjoint domain and neither in the nested one. -/
def mixedNormalizedRowCharts : Finset (Finset K) :=
  ((Finset.univ : Finset K).powersetCard 5).filter fun Z =>
    (∑ u ∈ Z,u) = 0 ∧ (Z ∩ ({-1,1} : Finset K)).card = 1

/-- Mixed charts pairing normalized rows with endpoint choices. -/
def mixedOneRepeatCharts : Finset OneRepeatNormalizedChart :=
  mixedNormalizedRowCharts.biUnion fun Z =>
    (({-1,1} : Finset K)ᶜ).biUnion fun h =>
      (((({-1,1} : Finset K)ᶜ).erase h).powersetCard 4).image fun H => ⟨Z,h,H⟩

private theorem one_short_omitted {X Y : Finset K} (y2 : Y.card = 2)
    (one : (X ∩ Y).card = 1) : (Xᶜ ∩ Y).card = 1 := by
  classical
  have apart : Disjoint (X ∩ Y) (Xᶜ ∩ Y) := by
    refine Finset.disjoint_left.mpr fun x ha hb => ?_
    exact Finset.mem_compl.mp (Finset.mem_inter.mp hb).1 (Finset.mem_inter.mp ha).1
  have cover : (X ∩ Y) ∪ (Xᶜ ∩ Y) = Y := by
    ext x
    by_cases hit : x ∈ X <;> simp [hit]
  have count := Finset.card_union_of_disjoint apart
  rw [cover,y2,one] at count
  omega

theorem NativeLabels.mixed_normalized_row_mem
    {U V : Shore} {α β : Fin 2} {h : K} (L : NativeLabels U V α β h)
    (q : C22ProjectiveRoot) (positive : (U,V) ∈ positiveSites q 8 8)
    (shared : keys V β ∩ keys V (opp β) = {h}) (major : (keys U α).card = 6)
    (one : doubles U = 1) :
    let R := oneRepeatEndpointNormalize (L.y 0).val (L.y 1).val
    ((keys U α)ᶜ).image R ∈ mixedNormalizedRowCharts := by
  classical
  let X := keys U α
  let Y := keys U (opp α)
  let R := oneRepeatEndpointNormalize (L.y 0).val (L.y 1).val
  have injective : Function.Injective R := oneRepeatEndpointNormalize_inj L.distinctY
  have ends := oneRepeatEndpointNormalize_ends L.distinctY
  have endImage : Y.image R = {-1,1} := by
    rw [show Y = {(L.y 0).val,(L.y 1).val} from L.short,
      Finset.image_insert,Finset.image_singleton]
    dsimp only [R]
    rw [ends.1,ends.2]
  have y2 : Y.card = 2 := by
    rw [← Fintype.card_coe,← Fintype.card_congr L.y]
    decide
  have overlap : (X ∩ Y).card = 1 := by
    change (keys U α ∩ keys U (opp α)).card = 1
    have hα : α = 0 ∨ α = 1 := (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) α
    rcases hα with rfl | rfl
    · rw [show opp (0 : Fin 2) = 1 by decide,key_inter,one]
    · rw [show opp (1 : Fin 2) = 0 by decide,Finset.inter_comm,key_inter,one]
  have omitted := one_short_omitted y2 overlap
  have mean := oneRepeat_mean_of_W_main_low_zeros
    (fun i => (L.z i).val) (fun i => (L.a i).val)
    (L.y 0).val (L.y 1).val h (L.e 0).val (L.e 1).val (∑ x ∈ keys U α,x)
    (Subtype.val_injective.comp L.z.injective) (Subtype.val_injective.comp L.a.injective)
    (fun i => L.avoid i 0) (fun i => L.avoid i 1) L.distinctY
    (L.notShared 0) (L.notShared 1) L.distinctE L.complementSum
    ⟨L.positive_W_low q positive shared (d := 11) (by decide),
     L.positive_W_low q positive shared (d := 12) (by decide)⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,
    row_centered_from_mean L.distinctY major mean,?_⟩
  · rw [Finset.card_image_of_injective _ injective,Finset.card_compl,major]
    decide
  · change ((Xᶜ).image R ∩ ({-1,1} : Finset K)).card = 1
    rw [← endImage,← Finset.image_inter _ _ injective,
      Finset.card_image_of_injective _ injective,omitted]

theorem mixed_chart_row {A : OneRepeatNormalizedChart} (known : A ∈ mixedOneRepeatCharts) :
    A.Z ∈ mixedNormalizedRowCharts := by
  classical
  obtain ⟨Z,z,tail⟩ := Finset.mem_biUnion.mp known
  obtain ⟨h,_,tail⟩ := Finset.mem_biUnion.mp tail
  obtain ⟨H,_,rfl⟩ := Finset.mem_image.mp tail
  exact z

theorem mixed_chart_one_short {A : OneRepeatNormalizedChart}
    (known : A ∈ mixedOneRepeatCharts) : (A.Z ∩ ({-1,1} : Finset K)).card = 1 :=
  (Finset.mem_filter.mp (mixed_chart_row known)).2.2

/-- Native chart selection for exactly one repeated row key and one
repeated column key. It uses the actual h, Y, and exclusive column pair. -/
theorem NativeLabels.positive_mixed_chart_mem
    {U V : Shore} {α β : Fin 2} {h : K} (L : NativeLabels U V α β h)
    (q : C22ProjectiveRoot) (positive : (U,V) ∈ positiveSites q 8 8)
    (shared : keys V β ∩ keys V (opp β) = {h}) (major : (keys U α).card = 6)
    (one : doubles U = 1) :
    let R := oneRepeatEndpointNormalize (L.y 0).val (L.y 1).val
    let T := oneRepeatEndpointNormalize (L.e 0).val (L.e 1).val
    (⟨((keys U α)ᶜ).image R,T h,
      (omittedCols (keys V β) (keys V (opp β))).image T⟩ :
      OneRepeatNormalizedChart) ∈ mixedOneRepeatCharts := by
  classical
  let R := oneRepeatEndpointNormalize (L.y 0).val (L.y 1).val
  let T := oneRepeatEndpointNormalize (L.e 0).val (L.e 1).val
  have inj : Function.Injective T := oneRepeatEndpointNormalize_inj L.distinctE
  have ends := oneRepeatEndpointNormalize_ends L.distinctE
  have notE : T h ∉ ({-1,1} : Finset K) := by
    intro hm
    rcases Finset.mem_insert.mp hm with eq | eq
    · exact L.notShared 0 (inj (ends.1.trans eq.symm))
    · exact L.notShared 1 (inj (ends.2.trans (Finset.mem_singleton.mp eq).symm))
  apply Finset.mem_biUnion.mpr
  refine ⟨((keys U α)ᶜ).image R,L.mixed_normalized_row_mem q positive shared major one,?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨T h,Finset.mem_compl.mpr notE,?_⟩
  apply Finset.mem_image.mpr
  let H := omittedCols (keys V β) (keys V (opp β))
  refine ⟨H.image T,Finset.mem_powersetCard.mpr ⟨?_,?_⟩,rfl⟩
  · intro u hu
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp hu
    have clear : x ∉ keys V (opp β) := by
      have hc : x ∈ (keys V β ∪ keys V (opp β))ᶜ := hx
      exact fun hh => Finset.mem_compl.mp hc (Finset.mem_union_right _ hh)
    have rep : h ∈ keys V (opp β) :=
      (Finset.mem_inter.mp (show h ∈ keys V β ∩ keys V (opp β) by rw [shared]; simp)).2
    have inN (j : Fin 2) : (L.e j).val ∈ keys V (opp β) :=
      Finset.mem_of_mem_erase (L.e j).property
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_compl.mpr ?_⟩
    · intro e
      exact clear ((inj (eq.trans e)).symm ▸ rep)
    · intro hm
      rcases Finset.mem_insert.mp hm with e | e
      · exact clear ((inj (eq.trans (e.trans ends.1.symm))).symm ▸ inN 0)
      · have last := Finset.mem_singleton.mp e
        exact clear ((inj (eq.trans (last.trans ends.2.symm))).symm ▸ inN 1)
  · rw [Finset.card_image_of_injective _ inj,← Fintype.card_coe,← Fintype.card_congr L.a]
    decide

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
