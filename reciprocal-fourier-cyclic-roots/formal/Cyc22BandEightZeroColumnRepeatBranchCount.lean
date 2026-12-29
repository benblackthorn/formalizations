module

public import Cyc22BandEightSkewBranchMembership
public import Cyc22BandEightConstantPositiveTotal

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open scoped Classical
open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Ordered width eight, original majority sizes (6,5) and no repeat in V. -/
@[expose] noncomputable def positives65NoColumnRepeat
    (q : C22ProjectiveRoot) : Finset Masks :=
  (positiveSites q 8 8).filter fun T =>
    majority T.1 = 6 ∧ majority T.2 = 5 ∧ doubles T.2 = 0

attribute [local irreducible] skewNecessaryMasks ConstantColumns.columns

theorem constant_and_skew_candidates_disjoint (q : C22ProjectiveRoot) :
    Disjoint (ConstantMasks.constantPositive q) skewNecessaryMasks := by
  apply Finset.disjoint_left.mpr
  rintro ⟨U,V⟩ const skew
  exact (skewNecessaryMasks_structure skew).2.2.2
    (ConstantMasks.constantPositive_mem.mp const).2.2.2.2

/-- Upper classification: every actual positive mask belongs to one of
the two disjoint original labelled branches, without a skew converse. -/
theorem positives65NoColumnRepeat_subset_branches (q : C22ProjectiveRoot) :
    positives65NoColumnRepeat q ⊆ ConstantMasks.constantPositive q ∪ skewNecessaryMasks := by
  rintro ⟨U,V⟩ p
  have h : (U,V) ∈ positiveSites q 8 8 ∧ majority U=6 ∧ majority V=5 ∧ doubles V=0 := by
    simpa only [positives65NoColumnRepeat,Finset.mem_filter] using p
  obtain ⟨pos,u6,v5,noRepeat⟩ := h
  apply Finset.mem_union.mpr
  by_cases col : V ∈ ConstantColumns.columns
  · exact Or.inl (ConstantMasks.constantPositive_mem.mpr ⟨pos,u6,v5,noRepeat,col⟩)
  · exact Or.inr (positive_nonconstant_columns_mem_skew q pos u6 v5 noRepeat col)

/-- Sole pending mathematical binder: every labelled skew candidate is
positive at this same supplied q. Structural fit/nonconstant and both
cardinalities are already provided independently. -/
theorem positives65NoColumnRepeat_eq_branches (q : C22ProjectiveRoot)
    (skew_positive : ∀ T ∈ skewNecessaryMasks,T ∈ positiveSites q 8 8) :
    positives65NoColumnRepeat q = ConstantMasks.constantPositive q ∪ skewNecessaryMasks := by
  apply Finset.Subset.antisymm (positives65NoColumnRepeat_subset_branches q)
  rintro ⟨U,V⟩ p
  rcases Finset.mem_union.mp p with p | p
  · obtain ⟨pos,u6,v5,noRepeat,_⟩ := ConstantMasks.constantPositive_mem.mp p
    exact Finset.mem_filter.mpr ⟨pos,u6,v5,noRepeat⟩
  · obtain ⟨u6,v5,noRepeat,_⟩ := skewNecessaryMasks_structure p
    exact Finset.mem_filter.mpr ⟨skew_positive _ p,u6,v5,noRepeat⟩

/-- Conditional count only of the exact original (6,5) ordered width-eight
no-column-repeat sector. The positive G/H/J converse has not been assumed
elsewhere or turned into a property of the labelled candidate finset. -/
theorem positives65NoColumnRepeat_card (q : C22ProjectiveRoot)
    (skew_positive : ∀ T ∈ skewNecessaryMasks,T ∈ positiveSites q 8 8) :
    (positives65NoColumnRepeat q).card = 314600 := by
  rw [positives65NoColumnRepeat_eq_branches q skew_positive,
    Finset.card_union_of_disjoint (constant_and_skew_candidates_disjoint q),
    (ConstantMasks.labelled_constantPositive q).1,skewNecessaryMasks_card]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
