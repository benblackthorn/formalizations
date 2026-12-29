module

public import BHP8OcticGrid
public import BHP8OcticRows
public import BHP8OcticLetter
public import BHP8AxisGram

public section

/- Integral receipts, no assigned labels beyond the original Site.
   Each operator test has at most one product on either side. -/
namespace Butson.EightMoment.Exact
open Butson.EightMoment.Rotation (area Projection)

/-- Rational scalar represented by an integer over a positive natural denominator. -/
structure Frac where
  /-- Signed numerator of the scale factor. -/
  m : ℤ
  /-- Natural denominator common to the scaled entries. -/
  n : ℕ
  /-- The scale factor has a nonzero denominator, so its exact value is defined. -/
  nz : n ≠ 0

/-- Interpret the exact rational scalar as a complex number. -/
noncomputable def Frac.value (x : Frac) : ℂ := (x.m : ℂ) / (x.n : ℂ)

/-- Multiply every matrix entry by an exact rational scalar. -/
@[expose] def scaleBy (x : Frac) (A : Sheet) : Sheet := rational x.m x.n x.nz A
/-- Negate all numerators while keeping the denominator. -/
@[expose] def opposite (A : Sheet) : Sheet := rational (-1) 1 one_ne_zero A
/-- Subtract exact matrices using addition and negation. -/
@[expose] def difference (A B : Sheet) : Sheet := combine A (opposite B)

theorem scale_eq (z : ℂ) (x : Frac) (A : Sheet) :
    unpack z (scaleBy x A) = x.value • unpack z A := unpack_rat z x.m x.n x.nz A

theorem opposite_eq (z : ℂ) (A : Sheet) : unpack z (opposite A) = -unpack z A := by
  rw [opposite,unpack_rat]
  simp

theorem difference_eq (z : ℂ) (A B : Sheet) :
    unpack z (difference A B) = unpack z A - unpack z B := by
  rw [difference,unpack_combine,opposite_eq,sub_eq_add_neg]

/-- Rational parameters for the axis Gram matrix and rotation rules. -/
structure Coeff where
  /-- Common cosine of the two rotations. -/
  cos : Frac
  /-- Inner product of the two unit axes. -/
  dot : Frac
  /-- Coefficient of the projected axis in the rotation formula. -/
  skew : Frac
  /-- Squared sine of the rotation angle. -/
  sineSq : Frac
  /-- Squared transverse length accounting for both the angle and the axis separation. -/
  volume : Frac

/-- Relations between the exact rational parameters and the two complex scalars. -/
structure Values (a : Coeff) (c t : ℂ) : Prop where
  /-- The stored cosine represents `c`. -/
  cos : a.cos.value = c
  /-- The stored axis inner product represents `t`. -/
  dot : a.dot.value = t
  /-- The projected-axis coefficient is `(1-c)t`. -/
  skew : a.skew.value = (1-c)*t
  /-- The squared sine is `1-c²`. -/
  sineSq : a.sineSq.value = 1-c^2
  /-- The transverse scale is `(1-c²)(1-t²)`. -/
  volume : a.volume.value = area c t

/-- Exact coefficients for the block with cosine `-2/3` and axis inner product `-1/5`. -/
@[expose] def firstCoeffs : Coeff :=
  ⟨⟨-2,3,by decide⟩,⟨-1,5,by decide⟩,⟨-1,3,by decide⟩,⟨5,9,by decide⟩,⟨8,15,by decide⟩⟩

/-- Exact coefficients for the quarter-turn block with axis inner product `1/3`. -/
@[expose] def secondCoeffs : Coeff :=
  ⟨⟨0,1,one_ne_zero⟩,⟨1,3,by decide⟩,⟨1,3,by decide⟩,⟨1,1,one_ne_zero⟩,⟨8,9,by decide⟩⟩

theorem first_values : Values firstCoeffs (-2/3) (-1/5) := by
  constructor <;> norm_num [firstCoeffs,Frac.value,area]

theorem second_values : Values secondCoeffs 0 (1/3) := by
  constructor <;> norm_num [secondCoeffs,Frac.value,area]

/-- Trace equality measured on the numerator matrix after clearing the common denominator. -/
@[expose] def TraceAt (A : Sheet) (n : ℕ) : Prop := diag A = whole ((A.den : ℤ) * (n : ℤ))

/-- Exact self-adjoint idempotent with prescribed trace. -/
structure CheckedProjection (A : Sheet) (n : ℕ) : Prop where
  /-- The matrix is unchanged by conjugate transpose. -/
  self : EqualRows (adj A) A
  /-- The matrix equals its square after clearing denominators. -/
  idem : EqualRows (product A A) A
  /-- The prescribed trace gives the dimension of the projected subspace. -/
  tr : TraceAt A n

theorem project {A : Sheet} {n : ℕ} (h : CheckedProjection A n) :
    Projection (unpack (root 8) A) n := by
  refine ⟨?_,read_multiply fourth A A A h.idem,unpack_trace (root 8) A n h.tr⟩
  exact (unpack_adj fourth unit_norm A).symm.trans (read_rows (root 8) h.self)

end Butson.EightMoment.Exact
