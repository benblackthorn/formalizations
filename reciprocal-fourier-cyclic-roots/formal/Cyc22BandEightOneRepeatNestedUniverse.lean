module

public import Cyc22BandEightOneRepeatNestedRowCharts

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open scoped BigOperators
open AdjFold.Twelve (opp)
open ZeroRepeat (omittedCols)

/-- The twelve centered five-sets in the nested pool. The first eight
contain zero; the last four have a nonzero centered triple complement
inside the eight nonzero permitted keys. -/
@[expose] def nestedNormalizedRowsLiteral : Finset (Finset K) :=
  {{0,2,3,8,9},{0,2,4,7,9},{0,2,5,6,9},{0,3,4,7,8},
   {0,3,5,6,8},{0,4,5,6,7},{0,2,5,7,8},{0,3,4,6,9},
   {4,5,7,8,9},{2,3,4,6,7},{3,6,7,8,9},{2,3,4,5,8}}

/-- Only a closed 126-subset row-shape check. No variable determinant,
prime evaluation or external shortlist is read here. -/
theorem nestedNormalizedRows_read : nestedNormalizedRowCharts = nestedNormalizedRowsLiteral := by
  decide +kernel

private theorem nested_rows_exclude {Z : Finset K} (mem : Z ∈ nestedNormalizedRowCharts) :
    Z ⊆ ({-1,1} : Finset K)ᶜ :=
  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp mem).1).1

/-- The repeat still avoids the column endpoint pair; H is a four-subset
of the eight labels other than that pair and h. Row and column endpoint
normalizations remain independent and the nested row constraint is new. -/
def nestedOneRepeatCharts : Finset OneRepeatNormalizedChart :=
  nestedNormalizedRowCharts.biUnion fun Z =>
    (({-1,1} : Finset K)ᶜ).biUnion fun h =>
      (((({-1,1} : Finset K)ᶜ).erase h).powersetCard 4).image
        fun H => ⟨Z,h,H⟩

/-- Native introduction rule for the structural chart domain. -/
theorem nested_chart_mem_of_labels {A : OneRepeatNormalizedChart}
    (rows : A.Z ∈ nestedNormalizedRowCharts)
    (h : A.h ∈ ({-1,1} : Finset K)ᶜ)
    (ha : A.H.card = 4)
    (avoid : ∀ x ∈ A.H, x ≠ -1 ∧ x ≠ 1 ∧ x ≠ A.h) :
    A ∈ nestedOneRepeatCharts := by
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨A.Z,rows,?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨A.h,h,?_⟩
  apply Finset.mem_image.mpr
  refine ⟨A.H,Finset.mem_powersetCard.mpr ⟨?_,ha⟩,?_⟩
  · intro x hx
    obtain ⟨l,r,m⟩ := avoid x hx
    exact Finset.mem_erase.mpr ⟨m,Finset.mem_compl.mpr (by simp [l,r])⟩
  · cases A; rfl

theorem nested_chart_row {A : OneRepeatNormalizedChart} (known : A ∈ nestedOneRepeatCharts) :
    A.Z ∈ nestedNormalizedRowCharts := by
  classical
  obtain ⟨Z,z,tail⟩ := Finset.mem_biUnion.mp known
  obtain ⟨h,_,tail⟩ := Finset.mem_biUnion.mp tail
  obtain ⟨H,_,rfl⟩ := Finset.mem_image.mp tail
  exact z

theorem nested_chart_avoids_short {A : OneRepeatNormalizedChart}
    (known : A ∈ nestedOneRepeatCharts) (z : K) (mem : z ∈ A.Z) :
    z ≠ -1 ∧ z ≠ 1 := by
  have absent := Finset.mem_compl.mp (nested_rows_exclude (nested_chart_row known) mem)
  refine ⟨?_,?_⟩
  · intro eq
    exact absent (by simp [eq])
  · intro eq
    exact absent (by simp [eq])

/-- Exact finite chart counterpart of the overlap-two native labels.
No disjoint-row admitted list and no order-1013 rejection is used. -/
theorem NativeLabels.positive_nested_chart_mem
    {U V : Shore} {α β : Fin 2} {h : K} (L : NativeLabels U V α β h)
    (q : C22ProjectiveRoot) (positive : (U,V) ∈ positiveSites q 8 8)
    (shared : keys V β ∩ keys V (opp β) = {h}) (major : (keys U α).card = 6)
    (doubled : doubles U = 2) :
    let R := oneRepeatEndpointNormalize (L.y 0).val (L.y 1).val
    let T := oneRepeatEndpointNormalize (L.e 0).val (L.e 1).val
    (⟨((keys U α)ᶜ).image R,T h,
      (omittedCols (keys V β) (keys V (opp β))).image T⟩ :
      OneRepeatNormalizedChart) ∈ nestedOneRepeatCharts := by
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
  refine ⟨((keys U α)ᶜ).image R,L.positive_nested_normalized_row_mem
    q positive shared major doubled,?_⟩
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

theorem nested_chart_cases {A : OneRepeatNormalizedChart} (known : A ∈ nestedOneRepeatCharts) :
    A.Z ∈ nestedNormalizedRowCharts ∧ A.h ∈ ({-1,1} : Finset K)ᶜ ∧
      ∀ u ∈ A.H, u ≠ (1 : K) ∧ u ≠ (10 : K) ∧ u ≠ A.h := by
  classical
  obtain ⟨Z,hZ,tail⟩ := Finset.mem_biUnion.mp known
  obtain ⟨h,hh,tail⟩ := Finset.mem_biUnion.mp tail
  obtain ⟨H,hH,eq⟩ := Finset.mem_image.mp tail
  subst A
  refine ⟨hZ,hh,?_⟩
  intro u hu
  have pool := (Finset.mem_powersetCard.mp hH).1 hu
  have outside := Finset.mem_compl.mp (Finset.mem_erase.mp pool).2
  refine ⟨?_,?_,(Finset.mem_erase.mp pool).1⟩
  · intro e
    exact outside (by simp [e])
  · intro e
    exact outside (by simp [e,show (10 : K) = -1 by decide])

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
