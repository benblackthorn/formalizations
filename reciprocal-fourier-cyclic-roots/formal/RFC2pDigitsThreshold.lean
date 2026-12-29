module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.C2pNewton.Digits

open scoped BigOperators

noncomputable section

variable {α β K : Type*} [Field K] [Fintype α] [Fintype β] {d : ℕ}

omit [Fintype β] in
private theorem chooseCols (A : Matrix α β K) (hd : d ≤ A.rank) :
    ∃ c : Fin d → β, (A.submatrix id c).rank = d := by
  classical
  rw [← A.finrank_span_range_col] at hd
  obtain ⟨f,hf,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.col)
  let i : Fin d → Fin (Module.finrank K (Submodule.span K (Set.range A.col))) :=
    fun u => ⟨u.val,lt_of_lt_of_le u.isLt hd⟩
  have hi' : Function.Injective i := by
    intro x y h
    have hc := congrArg Fin.val h
    exact Fin.ext hc
  let c : Fin d → β := fun u => Classical.choose (hf (i u))
  have hc : (A.submatrix id c).col = f ∘ i := by
    funext u
    exact Classical.choose_spec (hf (i u))
  refine ⟨c,?_⟩
  rw [← Matrix.finrank_span_range_col,hc,finrank_span_eq_card (hi.comp i hi'),
    Fintype.card_fin]

/-- A threshold, not just the top witness: d can be strictly less
than the rank and the original array may be rectangular. -/
theorem rank_test (A : Matrix α β K) :
    d ≤ A.rank ↔ ∃ (I : Fin d → α) (J : Fin d → β), (A.submatrix I J).det ≠ 0 := by
  constructor
  · intro hd
    obtain ⟨J,hJ⟩ := chooseCols A hd
    let B := A.submatrix id J
    have hb : d ≤ B.transpose.rank := by
      rw [Matrix.rank_transpose]
      exact hJ.ge
    obtain ⟨I,hI⟩ := chooseCols B.transpose hb
    let D := A.submatrix I J
    have hs : D.transpose.rank = d := hI
    have hc : D.rank = Fintype.card (Fin d) := by
      rw [← Matrix.rank_transpose D,hs,Fintype.card_fin]
    have hu := Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hc)
    exact ⟨I,J,(D.isUnit_iff_isUnit_det.mp hu).ne_zero⟩
  · rintro ⟨I,J,h⟩
    have he := Matrix.rank_submatrix_le A I J
    rw [Matrix.rank_of_det_ne_zero h,Fintype.card_fin] at he
    exact he

end

end Legendre.Kary.Signed.C2pNewton.Digits
