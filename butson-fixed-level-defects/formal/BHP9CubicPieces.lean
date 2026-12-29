module

public import BHP9CircleOrbit
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import BHP9CubicAngle

public section

/- Distinct phases give genuinely orthogonal projectors on the original
   whole action. Even the idempotence claims are consequences. -/
noncomputable section
namespace BHP9.Packing

variable {J : Type} [Fintype J] [DecidableEq J]
variable {X P Q R : Matrix J J ℂ} {a b : ℂ}

private theorem dual_eigen (hx : star X * X = 1) (ha : star a * a = 1)
    (p : X * P = a • P) : star P * X = a • star P := by
  have t : star X * P = star a • P := by
    calc
      _ = star X * ((star a * a) • P) := by rw [ha,one_smul]
      _ = _ := by rw [← smul_smul,← p,Matrix.mul_smul,← mul_assoc,hx,one_mul]
  have u := congrArg star t
  change star (star X * P) = star (star a • P) at u
  rw [star_mul,star_star,Matrix.star_eq_conjTranspose (star a • P),
    Matrix.conjTranspose_smul,star_star,← Matrix.star_eq_conjTranspose] at u
  exact u

private theorem orthogonal (hx : star X * X = 1) (ha : star a * a = 1)
    (p : X * P = a • P) (q : X * Q = b • Q) (sep : a ≠ b) :
    star P * Q = 0 := by
  have t : (a-b) • (star P * Q) = 0 := by
    rw [sub_smul, ← Matrix.smul_mul, ← dual_eigen hx ha p, mul_assoc, q,
      Matrix.mul_smul, sub_self]
  calc
    _ = ((a-b)⁻¹*(a-b)) • (star P * Q) := by
      rw [inv_mul_cancel₀ (sub_ne_zero.mpr sep),one_smul]
    _ = _ := by rw [← smul_smul,t,smul_zero]

omit [DecidableEq J] in
private theorem reverse_zero (h : star P * Q = 0) : star Q * P = 0 := by
  simpa only [star_mul,star_zero,star_star] using congrArg star h

private theorem single_piece (e : P + Q + R = 1)
    (h : star P * Q = 0) (k : star P * R = 0) :
    star P = P ∧ P * P = P := by
  have t : star P * P = star P := by
    have u := congrArg (fun D => star P * D) e
    change star P * (P + Q + R) = star P * 1 at u
    rwa [mul_add,mul_add,h,k,add_zero,add_zero,mul_one] at u
  have u : star P * P = P := by
    simpa only [star_mul,star_star] using congrArg star t
  have self := t.symm.trans u
  exact ⟨self,by rwa [self] at u⟩

/-- Pairwise orthogonal self-adjoint idempotents for the three spectral components. -/
structure Pieces (P Q R : Matrix J J ℂ) : Prop where
  /-- The fixed component is an orthogonal projection. -/
  fixed : star P = P ∧ P * P = P
  /-- The positive-phase component is an orthogonal projection. -/
  pos : star Q = Q ∧ Q * Q = Q
  /-- The negative-phase component is an orthogonal projection. -/
  neg : star R = R ∧ R * R = R
  /-- The fixed projection annihilates the positive component. -/
  fp : P * Q = 0
  /-- The fixed projection annihilates the negative component. -/
  fn : P * R = 0
  /-- The positive projection annihilates the negative component. -/
  pn : Q * R = 0

variable {G : Type} [Group G] {A : G →* Matrix J J ℂ} {g : G}

theorem Orbit.pieces (s : Orbit A g) (hx : star (A g) * A g = 1)
    (sep : phase s.angle ≠ phase (-s.angle)) :
    Pieces s.fixed s.pos s.neg := by
  have pn : star s.pos * s.neg = 0 := by
    refine orthogonal hx ?_ s.up s.down sep
    rw [Complex.star_def,← phase_neg,mul_comm,phase_inverse]
  have ef : A g * s.fixed = (1 : ℂ) • s.fixed := by rw [s.steady,one_smul]
  have e1 : (1 : ℂ) ≠ phase s.angle := by
    intro e
    apply sep
    rw [phase_neg,← e,map_one]
  have e2 : (1 : ℂ) ≠ phase (-s.angle) := by
    intro e
    have t := phase_inverse s.angle
    rw [← e,mul_one] at t
    exact e1 t.symm
  have fp := orthogonal hx (by rw [star_one,one_mul]) ef s.up e1
  have fn := orthogonal hx (by rw [star_one,one_mul]) ef s.down e2
  have hp := single_piece s.cover fp fn
  have hq := single_piece
    (show s.pos + s.fixed + s.neg = 1 by rw [add_comm s.pos,s.cover])
    (reverse_zero fp) pn
  have hr := single_piece
    (show s.neg + s.fixed + s.pos = 1 by rw [add_assoc,add_comm s.neg,s.cover])
    (reverse_zero fn) (reverse_zero pn)
  rw [hp.1] at fp fn
  rw [hq.1] at pn
  exact ⟨hp,hq,hr,fp,fn,pn⟩

end BHP9.Packing
end
