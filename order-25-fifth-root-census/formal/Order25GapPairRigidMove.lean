module

public import Order25GapPairOriginalDomain

public section

/- Move only the two known physical origins; arbitrary relabellings have not been restricted. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Rigid

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open Strips (ray small)

/-- The exceptional exponent table in coordinates centered at row one and fibre four. -/
@[expose]
def centered (z : Params) : EMatrix := fun i j =>
  i.2*j.1 + ray j.1 i.1 * j.2 + small z i.1 j.1

/-- Translate the outer label by b without changing the inner position. -/
def move (b : F) : Equiv.Perm Axis where
  toFun i := (i.1+b,i.2)
  invFun i := (i.1-b,i.2)
  left_inv i := by simp
  right_inv i := by simp

theorem centered_read (z : Params) : Compare (shifted z) (centered z) := by
  refine compare_iff.mpr ⟨move 1,move 4,fun i => -(4*i.2),fun j => -j.2,?_⟩
  rintro ⟨u,x⟩ ⟨v,y⟩
  change x*v+ray v u*y+small z u v =
    (x*(v+4)+specialLabel (u+1) (v+4)*y+small z (u+1-1) (v+4-4)) + -(4*x) + -y
  rw [Strips.physical_ray,add_sub_cancel_right,add_sub_cancel_right]
  ring

theorem origin_col (z : Params) (i : Axis) : centered z i origin = 0 := by
  simp [centered,origin,small]

theorem origin_row (z : Params) (j : Axis) : centered z origin j = 0 := by
  simp [centered,origin,ray,small]

theorem rises (z : Params) (i j : Axis) :
    centered z (rise i) j - centered z i j = j.1 := by
  change (i.2+1)*j.1 + ray j.1 i.1 * j.2 + small z i.1 j.1 -
    (i.2*j.1 + ray j.1 i.1 * j.2 + small z i.1 j.1) = _
  ring

/-- Applying the row map U adds the same exponent word m to each row. -/
@[expose]
def Shift (A : EMatrix) (U : Axis → Axis) (m : Axis → F) :=
  ∀ i j, A (U i) j - A i j = m j

/-- Pull the fibre label back by the inverse permutation and subtract its value at the origin. -/
@[expose]
def multiplier (S : Equiv.Perm Axis) (j : Axis) : F :=
  (S.symm j).1 - (S.symm origin).1

theorem nonconstant (S : Equiv.Perm Axis) : ¬ ∀ j, multiplier S j = 0 := by
  intro h
  have e := (h (S (1,0))).trans (h (S (0,0))).symm
  simp only [multiplier,Equiv.symm_apply_apply] at e
  have t := congrArg (fun x => x + (S.symm origin).1) e
  rw [sub_add_cancel,sub_add_cancel] at t
  exact one_ne_zero t

theorem transport {A : EMatrix} {z : Params} {R S : Equiv.Perm Axis} {f g : Axis → F}
    (zero : ∀ i, A i origin=0) (e : Read A (centered z) R S f g) :
    ∃ U, Shift A U (multiplier S) := by
  let U := fun i => R (rise (R.symm i))
  refine ⟨U,?_⟩
  intro i j
  have diff (y : Axis) :
      A (U i) y - A i y + (f (rise (R.symm i))-f (R.symm i)) = (S.symm y).1 := by
    have h := rises z (R.symm i) (S.symm y)
    rw [e _ _,e _ _,S.apply_symm_apply,R.apply_symm_apply] at h
    unfold U
    rw [← h]
    ring
  have base := diff origin
  rw [zero,zero,sub_self,zero_add] at base
  unfold multiplier
  rw [← diff j,← base]
  ring

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Rigid
end
