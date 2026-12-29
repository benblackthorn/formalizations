module

public import BHP7Spread
public import BHC5RowFixed

public section

/-! The two row labels index the input and the output in opposite
order. The seed acts on the same coordinate vector in each equation. -/

noncomputable section
open BHP3Rect Butson.SheetMeasure
namespace Butson.EightGap

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

theorem link_iff {A : Matrix I I ℂ} (h : Physical.Balanced A) (X Z : I × I → ℂ) :
    link A X Z ↔ (rectangle A).mulVec Z = X := by
  let M : Matrix I I ℂ := Matrix.of fun k l => Z (k,l)
  have rd : link A X Z ↔ ∀ i,
      Physical.readRow A i (fun l => X (i,l)) = Physical.other A M i := by
    unfold link
    refine forall_congr' (fun i => ?_)
    rw [funext_iff]
    refine forall_congr' (fun k => ?_)
    simp only [Physical.readRow, Physical.other, M, Matrix.of_apply,
      mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  rw [rd]
  constructor
  · intro eq
    funext p
    rcases p with ⟨i,j⟩
    change (rectangle A).mulVec (Physical.vector M) (i,j) = X (i,j)
    rw [Physical.applied, ← eq i]
    exact congrFun (Physical.synth_read h i (fun l => X (i,l))) j
  · intro eq i
    have et : Physical.synthRow A i (Physical.other A M i) = fun l => X (i,l) := by
      funext j
      exact (Physical.applied A M i j).symm.trans (congrFun eq (i,j))
    rw [← et, Physical.read_synth h]

theorem coupled_fixed {J : Type} [Fintype J] (K : Matrix J J ℝ)
    {A : Matrix I I ℂ} (h : Physical.Balanced A) (Y : Matrix (J × I) (J × I) ℂ) :
    Y ∈ Numbered.rows (RingHom.id ℂ) (ordered K A) ↔
      ∀ a b, (rectangle A).mulVec (spread K Y b a) = spread K Y a b := by
  rw [coupled]
  exact forall_congr' (fun _ => forall_congr' (fun _ => link_iff h _ _))

end Butson.EightGap
end
