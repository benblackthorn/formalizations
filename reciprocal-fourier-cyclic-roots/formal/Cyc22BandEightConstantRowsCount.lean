module

public import Cyc22BandEightConstantRowsImage

public section

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.DoubleIndex
  (row_size)

attribute [local irreducible] rowsOne rowsTwo rows

theorem counts_one : rowsOne.card = 220 := by
  rw [rowsOne, Finset.card_image_of_injective _ rowOne_inj, Finset.card_univ,
    Fintype.card_prod, row_size, Fintype.card_fin]

theorem counts_two : rowsTwo.card = 330 := by
  rw [rowsTwo, Finset.card_image_of_injective _ rowTwo_inj, Finset.card_univ,
    Fintype.card_prod, row_size, Fintype.card_fin]

theorem rows_disjoint : Disjoint rowsOne rowsTwo := by
  refine Finset.disjoint_left.mpr ?_
  intro U h₁ h₂
  have e₁ := (rowsOne_spec h₁).2.2
  have e₂ := (rowsTwo_spec h₂).2.2
  omega

theorem rows_spec {U : Shore} (h : U ∈ rows) :
    U.card = 8 ∧ majority U = 6 ∧ (doubles U = 1 ∨ doubles U = 2) := by
  rw [rows,Finset.mem_union] at h
  rcases h with h | h
  · obtain ⟨n,m,d⟩ := rowsOne_spec h
    exact ⟨n,m,Or.inl d⟩
  · obtain ⟨n,m,d⟩ := rowsTwo_spec h
    exact ⟨n,m,Or.inr d⟩

theorem filter_one : (rows.filter fun U => doubles U = 1) = rowsOne := by
  ext U
  rw [Finset.mem_filter,rows,Finset.mem_union]
  constructor
  · rintro ⟨h | h,d⟩
    · exact h
    · have h₂ := (rowsTwo_spec h).2.2
      omega
  · exact fun h => ⟨Or.inl h,(rowsOne_spec h).2.2⟩

theorem filter_two : (rows.filter fun U => doubles U = 2) = rowsTwo := by
  ext U
  rw [Finset.mem_filter,rows,Finset.mem_union]
  constructor
  · rintro ⟨h | h,d⟩
    · have h₁ := (rowsOne_spec h).2.2
      omega
    · exact h
  · exact fun h => ⟨Or.inr h,(rowsTwo_spec h).2.2⟩

theorem labelled_rows :
    rows.card = 550 ∧
    (rows.filter fun U => doubles U = 1).card = 220 ∧
    (rows.filter fun U => doubles U = 2).card = 330 := by
  rw [filter_one, filter_two, rows, Finset.card_union_of_disjoint rows_disjoint,
    counts_one, counts_two]
  exact ⟨rfl,rfl,rfl⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

end
