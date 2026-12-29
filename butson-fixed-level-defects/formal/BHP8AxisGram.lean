module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace

public section

/- Soundness interface only. The input equalities are on the original
   complex matrices, not floating-point orthogonality or numerical ranks. -/
noncomputable section

namespace Butson.EightMoment.Rotation

/-- Complex matrices acting on the indexed phase coordinates. -/
abbrev Mat (ι : Type) := Matrix ι ι ℂ
/-- Complex coordinate vectors indexed by the given finite set. -/
abbrev Vec (ι : Type) := ι → ℂ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Subspace fixed by the matrix, equal to its image when it is a projection. -/
@[expose] def block (K : Mat ι) : Submodule ℂ (Vec ι) where
  carrier := {x | Matrix.toLin' K x = x}
  zero_mem' := map_zero (Matrix.toLin' K)
  add_mem' {x y} hx hy := by
    change Matrix.toLin' K x = x at hx
    change Matrix.toLin' K y = y at hy
    change Matrix.toLin' K (x+y) = x+y
    rw [map_add,hx,hy]
  smul_mem' a x hx := by
    change Matrix.toLin' K x = x at hx
    change Matrix.toLin' K (a • x) = a • x
    rw [map_smul,hx]

theorem on_block {K : Mat ι} (x : block K) : K.mulVec x.val = x.val := x.property

/-- Self-adjoint projection of the indicated trace and hence rank. -/
structure Projection (K : Mat ι) (d : ℕ) : Prop where
  /-- The projection equals its conjugate transpose. -/
  self : K.conjTranspose = K
  /-- Applying the projection twice has the same effect as applying it once. -/
  idem : K * K = K
  /-- Trace specifying the dimension of the projected block. -/
  tr : K.trace = (d : ℂ)

theorem Projection.dimension {K : Mat ι} {d : ℕ} (p : Projection K d) :
    Module.finrank ℂ (block K) = d := by
  have h : LinearMap.IsProj (block K) (Matrix.toLin' K) :=
    { map_mem := fun x => by
        change K.mulVec (K.mulVec x) = K.mulVec x
        rw [Matrix.mulVec_mulVec,p.idem]
      map_id := fun _ hx => hx }
  have e := h.trace
  rw [Matrix.toLin'_apply', Matrix.trace_mulVecLin_eq,p.tr] at e
  exact Nat.cast_injective e.symm

/-- Product of the squared sine factor and the determinant of the two-axis Gram matrix. -/
@[expose] def area (c t : ℂ) : ℂ := (1-c^2)*(1-t^2)

/-- Gram identities for two axes and their transverse direction in a nine-dimensional block. -/
structure Gram (K R W J : Mat ι) (c t : ℂ) : Prop where
  /-- The enclosing projection has rank nine. -/
  whole : Projection K 9
  /-- The first axis has rank three. -/
  pole : Projection R 3
  /-- The first axis lies in the enclosing block. -/
  kr : K * R = R
  /-- The second axis map has image in the same block. -/
  kw : K * W = W
  /-- The transverse map also has image in the enclosing block. -/
  kj : K * J = J
  /-- The mutual inner product of the two axes is scaled by `t`. -/
  rw' : R * W = t • R
  /-- The second axis map is isometric on the first axis and zero on its orthogonal complement. -/
  ww : W.conjTranspose * W = R
  /-- The transverse image is perpendicular to the first axis. -/
  rj : R * J = 0
  /-- The transverse image is perpendicular to the second axis. -/
  wj : W.conjTranspose * J = 0
  /-- The transverse squared norm scales by `(1-c²)(1-t²)` on the first axis. -/
  jj : J.conjTranspose * J = area c t • R

/-- Reality and nondegeneracy conditions for extracting the oblique coordinates. -/
structure Proper (c t : ℂ) : Prop where
  /-- The axis inner product parameter is real. -/
  real_t : star t = t
  /-- The two-axis Gram matrix is invertible. -/
  det : 1-t^2 ≠ 0
  /-- The transverse scaling factor is nonzero. -/
  vol : area c t ≠ 0

/-- Three vectors from the first-axis subspace used as block coordinates. -/
abbrev Triple (R : Mat ι) := ↥(block R) × ↥(block R) × ↥(block R)

/-- Sum of the three components transported along the oblique frame. -/
@[expose] def mix (R W J : Mat ι) (x y z : Vec ι) : Vec ι :=
  R.mulVec x + W.mulVec y + J.mulVec z

variable {K R W J : Mat ι} {c t : ℂ}

theorem read_gram (p : Gram K R W J c t) (h : Proper c t) (x y z : block R) :
    let v := mix R W J x.val y.val z.val
    R.mulVec v = x.val + t • y.val ∧
    W.conjTranspose.mulVec v = t • x.val + y.val ∧
    J.conjTranspose.mulVec v = area c t • z.val := by
  have wr := congrArg Matrix.conjTranspose p.rw'
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,p.pole.self,h.real_t] at wr
  have jr := congrArg Matrix.conjTranspose p.rj
  rw [Matrix.conjTranspose_mul,p.pole.self,Matrix.conjTranspose_zero] at jr
  have jw := congrArg Matrix.conjTranspose p.wj
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_zero] at jw
  refine ⟨?_,?_,?_⟩ <;>
    simp only [mix,Matrix.mulVec_add,Matrix.mulVec_mulVec] <;>
    simp only [p.pole.idem,p.rw',p.rj,p.ww,p.wj,p.jj,wr,jr,jw,
      Matrix.zero_mulVec,Matrix.smul_mulVec,on_block x,on_block y,on_block z,zero_add,add_zero]

end Butson.EightMoment.Rotation
