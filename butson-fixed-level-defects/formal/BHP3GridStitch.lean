module

public import BHP3GridPrice

public section

/- An explicit family of operators, with no support condition yet
between pairs of singleton positions or pairs of triple positions. -/
namespace BHP3Rect.Paired
open BHP3Minor.Lift

/-- Matrix of coefficients acting on the scalar coordinates. -/
abbrev StripeArray := Solo → Solo → ℂ
/-- A three-by-three block for every ordered pair of nonzero frequencies. -/
abbrev LaneArray := Wave → Wave → Raw ℂ

/-- Act separately by scalar entries and by the array of three-dimensional blocks. -/
noncomputable def cloth (d : StripeArray) (H : LaneArray) (x : Vec) : Vec
  | .inl i => ∑ j : Solo, d i j * x (.inl j)
  | .inr (i,k) => (∑ j : Wave, (H i j).mulVec (colAt x j)) k

/-- Linear endomorphism with no cross terms between scalar and triple coordinates. -/
noncomputable def stitch (d : StripeArray) (H : LaneArray) : Vec →ₗ[ℂ] Vec where
  toFun := cloth d H
  map_add' x y := by
    funext p
    rcases p with (i|⟨i,k⟩)
    · simp only [cloth, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    · have plus (j : Wave) : colAt (x+y) j = colAt x j + colAt y j := rfl
      simp only [cloth, plus, Matrix.mulVec_add, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' c x := by
    funext p
    rcases p with (i|⟨i,k⟩)
    · change (∑ j : Solo, d i j * (c * x (.inl j))) =
        c * ∑ j : Solo, d i j * x (.inl j)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    · have times (j : Wave) : colAt (c • x) j = c • colAt x j := rfl
      change (∑ j : Wave, (H i j).mulVec (colAt (c • x) j)) k =
        (c • ∑ j : Wave, (H i j).mulVec (colAt x j)) k
      simp only [times, Matrix.mulVec_smul, Finset.smul_sum]

theorem stitch_solo (d : StripeArray) (H : LaneArray) (x : Vec) (i : Solo) :
    stitch d H x (.inl i) = ∑ j : Solo, d i j * x (.inl j) := by rfl

theorem stitch_col (d : StripeArray) (H : LaneArray) (x : Vec) (i : Wave) :
    colAt (stitch d H x) i = ∑ j : Wave, (H i j).mulVec (colAt x j) := by rfl

theorem same_cells {x y : Vec} (a : ∀ i : Solo, x (.inl i) = y (.inl i))
    (b : ∀ i : Wave, colAt x i = colAt y i) : x = y := by
  funext p
  rcases p with (i|⟨i,k⟩)
  · exact a i
  · exact congrFun (b i) k

end BHP3Rect.Paired
