module

public import Cyc22PaleyPascalGuard
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

open Legendre.Kary.Signed.C22PrimeNewton (atValue lift_rows)

private theorem pascal_columns {α β : Type} [Fintype α]
    (M : Matrix α β F) (k : ℕ) (hk : M.rank = k) :
    ∃ c : Fin k → β, (M.submatrix id c).rank = k := by
  classical
  subst k
  rw [← M.finrank_span_range_col]
  obtain ⟨g,hg,hs,_⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range M.col)
  let c := fun i => Classical.choose (hg i)
  have hc : (M.submatrix id c).col = g := by
    funext i
    exact Classical.choose_spec (hg i)
  refine ⟨c,?_⟩
  rw [← Matrix.finrank_span_range_col,hc,hs]

/-- Select the columns once, over F₁₁, then keep that submatrix
through both specializations of the same integral matrix. -/
theorem rectangular_pascal_lift {w : ℂ} (hw : IsPrimitiveRoot w 11)
    {α β : Type} [Fintype α] [Fintype β] (A : Matrix α β (Polynomial ℤ))
    (hi : LinearIndependent F (A.map (atValue (1 : F))).row) :
    (A.map (atValue w)).rank = Fintype.card α := by
  obtain ⟨c,hc⟩ := pascal_columns (A.map (atValue (1 : F))) _ hi.rank_matrix
  have hs : LinearIndependent F ((A.submatrix id c).map (atValue (1 : F))).row := by
    rw [← Matrix.submatrix_map]
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Set.finrank,Matrix.finrank_span_range_row,hc]
  have hu := lift_rows hw (A.submatrix id c) (Fintype.card_fin _).symm hs
  rw [← Matrix.submatrix_map] at hu
  refine le_antisymm (Matrix.rank_le_card_height _) ?_
  exact hu.symm.le.trans (Matrix.rank_submatrix_le (A.map (atValue w)) id c)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
