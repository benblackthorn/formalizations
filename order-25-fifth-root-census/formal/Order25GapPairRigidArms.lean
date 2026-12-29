module

public import Order25GapPairRigidMove

public section

/- Determine the actual normalized multiplier on each original axis, without an
   affine assumption on the comparison. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Rigid

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open Strips (ray small)
variable {z : Params} {U : Axis → Axis} {m : Axis → F}

theorem rows (e : Shift (centered z) U m) : ∃ c : F, ∀ j, m j = c*j.1 := by
  have coeff (i : Axis) (v : F) :
      ray v (U i).1-ray v i.1 = m (v,1)-m (v,0) := by
    rw [← e i _,← e i _]
    simp only [centered]
    ring
  let d := m (1,1)-m (1,0)
  have first (i : Axis) : (U i).1 = i.1+d := by
    have h : (U i).1-i.1=d := by
      simpa only [ray,ite_eq_right (one_ne_zero : (1:F) ≠ 0)] using coeff i 1
    rw [← h]
    ring
  have cubic (u : F) : (u+d)^3-u^3 = d^3 := by
    have h := (coeff (u,0) 0).trans (coeff (0,0) 0).symm
    simpa only [ray,ite_eq_left rfl,ite_true,first,zero_add,
      show (0:F)^3=0 by decide,sub_zero] using h
  have dead : d=0 := (show ∀ d : F, (1+d)^3-1^3=d^3 → (2+d)^3-2^3=d^3 → d=0
    by decide) d (cubic 1) (cubic 2)
  refine ⟨(U origin).2-origin.2,?_⟩
  intro j
  rw [← e origin j]
  simp only [centered,first,dead,add_zero]
  ring

theorem columns (e : Shift (transposed (centered z)) U m) : ∀ i, m i = 0 := by
  let d := m (0,1)
  have first (j : Axis) : (U j).1 = j.1+d := by
    have t : (U j).1-j.1=d := by
      simpa [transposed,centered,ray,small,d] using e j (0,1)
    rw [← t]
    ring
  have forced (u : F) :
      ((U (0,1)).2 - (U (0,0)).2) * ray d u = u^3 := by
    have both := (e (0,1) (u,0)).trans (e (0,0) (u,0)).symm
    have at0 : ray 0 u = u^3 := ite_eq_left rfl
    simp only [transposed,centered,first,zero_add,at0] at both
    calc
      _ = ((0:F)*d + ray d u*(U (0,1)).2 + small z u d -
          (0*0+u^3*1+small z u 0)) -
          (0*d + ray d u*(U (0,0)).2 + small z u d -
          (0*0+u^3*0+small z u 0)) + u^3 := by ring
      _ = _ := by rw [both]; ring
  have dead : d=0 := (show ∀ d t : F,
      t*ray d 1 = 1^3 → t*ray d 2 = 2^3 → d=0 by decide) d _ (forced 1) (forced 2)
  have mult (j i : Axis) : m i = ray j.1 i.1*((U j).2-j.2) := by
    rw [← e j i]
    simp only [transposed,centered,first,dead,add_zero]
    ring
  have parallel (u : F) : u^3 * (U (0,0)).2 = u * (U (1,0)).2 := by
    have t := (mult (0,0) (u,0)).symm.trans (mult (1,0) (u,0))
    simpa only [ray,ite_eq_left rfl,ite_true,
      ite_eq_right (one_ne_zero : (1:F) ≠ 0),sub_zero] using t
  have clear : (U (0,0)).2=0 := (show ∀ a b : F,
      1^3*a=1*b → 2^3*a=2*b → a=0 by decide) _ _ (parallel 1) (parallel 2)
  intro i
  rw [mult (0,0)]
  simp only [clear,sub_self,mul_zero]

theorem disjoint (z w : Params) :
    ¬Compare (transposed (centered z)) (centered w) := by
  intro c
  obtain ⟨R,S,f,g,e⟩ := compare_iff.mp c
  obtain ⟨U,h⟩ := transport (A := transposed (centered z)) (origin_row z) e
  exact nonconstant S (columns h)

theorem no_cross (z w : Params) : ¬ Compare (transposed (shifted z)) (shifted w) := by
  intro c
  exact disjoint z w (compare_join (compare_flip (compare_reverse (centered_read z)))
    (compare_join c (centered_read w)))

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Rigid
end
