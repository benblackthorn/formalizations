module

public import Order25WalkLines
import Order25WalkKeys

/-! Compute the contributions of the two dilation cases. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Walk
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open CountAct

theorem half (e : F) :
    score (step,(⟨4,by decide⟩,e)) = 25 := by
  have h := divided Cycles.half e
  rw [Fintype.card_fin] at h
  change 5 * score (step,(⟨4,by decide⟩,e)) = 125 at h
  omega

theorem twice (e : F) :
    score (step,(⟨2,by decide⟩,e)) = 5 := by
  have h := divided Cycles.double e
  rw [Fintype.card_fin] at h
  change 5 * score (step,(⟨2,by decide⟩,e)) = 25 at h
  omega

theorem thrice (e : F) :
    score (step,(⟨3,by decide⟩,e)) = 5 := by
  have h := divided Cycles.triple e
  rw [Fintype.card_fin] at h
  change 5 * score (step,(⟨3,by decide⟩,e)) = 25 at h
  omega

theorem dilation_cost (a : Aff) (h : a.1.val ≠ 1) :
    score (step,a) = if a.1.val=4 then 25 else 5 := by
  rcases a with ⟨⟨q,hq⟩,e⟩
  change q ≠ 1 at h
  change score (step,(⟨q,hq⟩,e)) = if q=4 then 25 else 5
  have allq : ∀ x : F, x ≠ 0 → x ≠ 1 → x=4 ∨ x=2 ∨ x=3 := by decide
  rcases allq q hq h with u|u|u <;> subst q
  · rw [ite_eq_left rfl]
    exact half e
  · rw [ite_eq_right (by decide : (2:F) ≠ 4)]
    exact twice e
  · rw [ite_eq_right (by decide : (3:F) ≠ 4)]
    exact thrice e

end Order25.RowIncidence.Geometry.Walk
