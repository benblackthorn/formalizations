module

public import BHP8AxisGram
public import BHP8AxisFrame

public section

/- Column actions in the same oblique coordinates (e,f,j), with
   j = sqrt(1-c²)(e × f). This is not an assertion about closure. -/
noncomputable section

namespace Butson.EightMoment.Rotation

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Action of the two generators in the three oblique coordinates of a rotation block. -/
structure Action (A D R W J : Mat ι) (c t : ℂ) : Prop where
  /-- The first generator fixes the first axis. -/
  ar : A * R = R
  /-- The second axis under the first generator gains the positive transverse component. -/
  aw : A * W = c • W + ((1-c)*t) • R + J
  /-- The first generator scales the transverse term by `c` and adds `(1−c²)(tR−W)`. -/
  aj : A * J = c • J + (1-c^2) • (t • R - W)
  /-- The second generator fixes the second axis. -/
  dw : D * W = W
  /-- The first axis under the second generator gains the negative transverse component. -/
  dr : D * R = c • R + ((1-c)*t) • W - J
  /-- The second generator scales the transverse term by `c` and adds `(1−c²)(R−tW)`. -/
  dj : D * J = c • J + (1-c^2) • (R - t • W)

variable {A D K R W J : Mat ι} {c t : ℂ}

/-- Coordinate action of the generator fixing the first axis. -/
@[expose] def aboutFirst (c t : ℂ) (v : Triple R) : Triple R :=
  (v.1 + ((1-c)*t) • v.2.1 + ((1-c^2)*t) • v.2.2,
   c • v.2.1 - (1-c^2) • v.2.2,
   v.2.1 + c • v.2.2)

/-- Coordinate action of the generator fixing the second axis. -/
@[expose] def aboutSecond (c t : ℂ) (v : Triple R) : Triple R :=
  (c • v.1 + (1-c^2) • v.2.2,
   ((1-c)*t) • v.1 + v.2.1 - ((1-c^2)*t) • v.2.2,
   c • v.2.2 - v.1)

theorem intertwine (p : Gram K R W J c t) (h : Proper c t)
    (a : Action A D R W J c t) (v : Triple R) :
    A.mulVec (frame p h v).val = (frame p h (aboutFirst c t v)).val ∧
    D.mulVec (frame p h v).val = (frame p h (aboutSecond c t v)).val := by
  constructor
  · change A.mulVec (mix R W J v.1.val v.2.1.val v.2.2.val) =
      mix R W J (v.1.val + ((1-c)*t) • v.2.1.val + ((1-c^2)*t) • v.2.2.val)
        (c • v.2.1.val - (1-c^2) • v.2.2.val)
        (v.2.1.val + c • v.2.2.val)
    funext i
    simp only [mix,Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_smul,
      Matrix.mulVec_mulVec,a.ar,a.aw,a.aj,Matrix.add_mulVec,Matrix.sub_mulVec,
      Matrix.smul_mulVec,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · change D.mulVec (mix R W J v.1.val v.2.1.val v.2.2.val) =
      mix R W J (c • v.1.val + (1-c^2) • v.2.2.val)
        (((1-c)*t) • v.1.val + v.2.1.val - ((1-c^2)*t) • v.2.2.val)
        (c • v.2.2.val - v.1.val)
    funext i
    simp only [mix,Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_smul,
      Matrix.mulVec_mulVec,a.dw,a.dr,a.dj,Matrix.add_mulVec,Matrix.sub_mulVec,
      Matrix.smul_mulVec,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring

end Butson.EightMoment.Rotation
