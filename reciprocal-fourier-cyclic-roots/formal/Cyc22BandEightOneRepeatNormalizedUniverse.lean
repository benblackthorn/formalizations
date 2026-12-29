module

public import Cyc22BandEightOneRepeatNativeLabels

import Mathlib.Data.Finset.Powerset

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open scoped BigOperators

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Both affine normalizations record the original two ordered endpoints.
As a set their normalized values are exactly −1 and +1. -/
@[expose] def normalizedEndpoints : Finset K := {-1,1}

theorem normalizedEndpoints_read : normalizedEndpoints = ({-1,1} : Finset K) := rfl

/-- Residues outside the normalized endpoints. -/
def normalizedFreeKeys : Finset K := normalizedEndpointsᶜ

/-- Three extra keys beside the two forced endpoints in Z. This is a
fixed 84-triple comparison, independent of determinant tests. -/
def normalizedRowTriples : Finset (Finset K) :=
  ((normalizedFreeKeys.powersetCard 3).filter fun S => (∑ u ∈ S,u) = 0)

/-- Explicit list of normalized triples for the row charts. -/
def normalizedRowTriplesLiteral : Finset (Finset K) :=
  {{0,2,-2},{0,3,-3},{0,4,-4},{0,5,-5},
   {2,3,-5},{-2,-3,5},{2,4,5},{-2,-4,-5}}

/-- Exact small enumeration of the three non-endpoint row keys; there
are no spectral or rank conditions in this finite comparison. -/
theorem normalizedRowTriples_read :
    normalizedRowTriples = normalizedRowTriplesLiteral := by
  decide

/-- The row universe used by the normalized order-22 one-repeat screen. -/
def oneRepeatNormalizedRows : Finset (Finset K) :=
  normalizedRowTriplesLiteral.image (normalizedEndpoints ∪ ·)

theorem normalized_row_mem (Z : Finset K) (hZ : Z.card = 5)
    (endpoints : normalizedEndpoints ⊆ Z) (centered : (∑ z ∈ Z,z) = 0) :
    Z ∈ oneRepeatNormalizedRows := by
  classical
  let T := Z \ normalizedEndpoints
  have disj : Disjoint normalizedEndpoints T := by
    apply Finset.disjoint_left.mpr
    intro u hu ht
    exact (Finset.mem_sdiff.mp ht).2 hu
  have restore : normalizedEndpoints ∪ T = Z := by
    ext u
    constructor
    · intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact endpoints hu
      · exact (Finset.mem_sdiff.mp hu).1
    · intro hu
      by_cases he : u ∈ normalizedEndpoints
      · exact Finset.mem_union_left _ he
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu,he⟩)
  have cards := Finset.card_union_of_disjoint disj
  have eCard : normalizedEndpoints.card = 2 := by decide
  rw [restore,hZ,eCard] at cards
  have ht : T.card = 3 := by omega
  have eSum : (∑ z ∈ normalizedEndpoints,z) = 0 := by decide
  have tSum := Finset.sum_union (f := fun z : K => z) disj
  rw [restore,centered,eSum,zero_add] at tSum
  have sub : T ⊆ normalizedFreeKeys := by
    intro u hu
    exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hu).2
  apply Finset.mem_image.mpr
  refine ⟨T,?_,restore⟩
  rw [← normalizedRowTriples_read]
  exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨sub,ht⟩,tSum.symm⟩

@[expose] section
/-- Normalized row omissions, repeated key and column omissions. -/
structure OneRepeatNormalizedChart where
  /-- Set of normalized omitted row keys. -/
  Z : Finset K
  /-- Key shared by the two column parities. -/
  h : K
  /-- Set of normalized omitted column keys. -/
  H : Finset K
  deriving DecidableEq
end

namespace OneRepeatNormalizedChart

/-- Normalized short columns consisting of the repeated key and the endpoints. -/
@[expose] def N (A : OneRepeatNormalizedChart) : Finset K := insert A.h normalizedEndpoints

/-- The actual majority columns: the other four lie outside the minority
shore and the repeated h is included once in each physical parity sheet. -/
@[expose] def C (A : OneRepeatNormalizedChart) : Finset K := insert A.h ((A.H ∪ A.N)ᶜ)

end OneRepeatNormalizedChart

/-- Four-element column choices outside the endpoints and repeated key. -/
def normalizedColumnPicks (h : K) : Finset (Finset K) :=
  (normalizedFreeKeys.erase h).powersetCard 4

/-- Exact finite chart domain: 8 row charts, 9 choices for the repeat and
a four-subset of the eight permitted long-column keys. -/
def oneRepeatNormalizedCharts : Finset OneRepeatNormalizedChart :=
  oneRepeatNormalizedRows.biUnion fun Z =>
    normalizedFreeKeys.biUnion fun h =>
      (normalizedColumnPicks h).image fun H => ⟨Z,h,H⟩

theorem normalized_chart_mem (Z H : Finset K) (h : K)
    (hZ : Z.card = 5) (endpoints : normalizedEndpoints ⊆ Z)
    (centered : (∑ z ∈ Z,z) = 0) (hn : h ∉ normalizedEndpoints)
    (hH : H.card = 4) («omit» : Disjoint H (insert h normalizedEndpoints)) :
    (⟨Z,h,H⟩ : OneRepeatNormalizedChart) ∈ oneRepeatNormalizedCharts := by
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨Z,normalized_row_mem Z hZ endpoints centered,?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨h,Finset.mem_compl.mpr hn,?_⟩
  apply Finset.mem_image.mpr
  refine ⟨H,Finset.mem_powersetCard.mpr ⟨?_,hH⟩,rfl⟩
  intro u hu
  have absent := Finset.disjoint_left.mp «omit» hu
  exact Finset.mem_erase.mpr
    ⟨fun eq => absent (eq.symm ▸ Finset.mem_insert_self h normalizedEndpoints),
      Finset.mem_compl.mpr fun he => absent (Finset.mem_insert_of_mem he)⟩

/-- Recover C from the literal old pair, not from any determinant output
or equality of the normalized cardinalities. -/
theorem normalized_major_recover (C₀ N₀ H : Finset K) (h : K)
    (shared : C₀ ∩ N₀ = {h}) (omitted : H = (C₀ ∪ N₀)ᶜ) :
    C₀ = insert h ((H ∪ N₀)ᶜ) := by
  classical
  ext u
  have mh : h ∈ C₀ ∩ N₀ := by rw [shared]; simp
  have repeatKey := (Finset.mem_inter.mp mh).1
  by_cases eq : u = h
  · subst u
    simp [repeatKey]
  · have separate (hc : u ∈ C₀) : u ∉ N₀ := by
      intro hn
      have hmem := Finset.mem_inter.mpr ⟨hc,hn⟩
      rw [shared,Finset.mem_singleton] at hmem
      exact eq hmem
    simp only [Finset.mem_insert,eq,false_or,omitted,Finset.mem_compl,Finset.mem_union,
      not_or]
    exact ⟨fun hc => ⟨fun h => h.1 hc,separate hc⟩,
      fun h => Classical.byContradiction fun hn => h.1 ⟨hn,h.2⟩⟩

theorem oneRepeatNormalizedRows_literal :
    oneRepeatNormalizedRows =
      {{0,1,2,9,10},{0,1,3,8,10},{0,1,4,7,10},{0,1,5,6,10},
       {1,2,3,6,10},{1,2,4,5,10},{1,5,8,9,10},{1,6,7,9,10}} := by
  decide

theorem normalizedFreeKeys_literal :
    normalizedFreeKeys = {0,2,3,4,5,6,7,8,9} := by
  decide

/-- Every admitted chart has the exact physical row key set and repeat
domain; no allowed long column meets either exclusive endpoint or h. -/
theorem normalized_chart_cases {A : OneRepeatNormalizedChart}
    (admitted : A ∈ oneRepeatNormalizedCharts) :
    A.Z ∈ oneRepeatNormalizedRows ∧ A.h ∈ normalizedFreeKeys ∧
      ∀ u ∈ A.H, u ≠ (1 : K) ∧ u ≠ (10 : K) ∧ u ≠ A.h := by
  classical
  obtain ⟨Z,hZ,h⟩ := Finset.mem_biUnion.mp admitted
  obtain ⟨h',hh,h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨H,hH,eq⟩ := Finset.mem_image.mp h
  subst A
  refine ⟨hZ,hh,?_⟩
  intro u hu
  have row := (Finset.mem_powersetCard.mp hH).1 hu
  have non := (Finset.mem_erase.mp row).2
  have forbidden : u ∉ normalizedEndpoints := Finset.mem_compl.mp non
  refine ⟨?_,?_,(Finset.mem_erase.mp row).1⟩
  · intro eq
    apply forbidden
    simp [normalizedEndpoints,eq]
  · intro eq
    apply forbidden
    rw [eq,show (10 : K) = -1 by decide]
    simp [normalizedEndpoints]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
