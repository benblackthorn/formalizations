module

public import BHP9CubicSplit
public import BHP9CubicPieces
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

import BHP9CubicAngle
import BHP9CubicEnergy
import BHP9CircleVelocity
import Mathlib.Tactic.Abel

public section

/- Trace and adjoint trace, not a multiplicity assumption, determine all
   three sizes. The cubic is tested on the entire normalized letter power. -/
noncomputable section
namespace BHP9.Packing

private theorem sizes {p q r a b t : ℂ} (sum : a + b = t) (sep : a ≠ b)
    (nt : 2 - t ≠ 0) (e : p + q + r = 36)
    (f : p + a*q + b*r = 30 + 3*t) (g : p + b*q + a*r = 30 + 3*t) :
    p = 30 ∧ q = 3 ∧ r = 3 := by
  have h : (a-b)*(q-r) = 0 := by
    calc
      _ = (p + a*q + b*r) - (p + b*q + a*r) := by ring
      _ = _ := by rw [f,g,sub_self]
  have qr := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr sep))
  rw [← qr] at e f
  have k : (2-t)*(q-3) = 0 := by
    calc
      _ = (p+q+q) - (p+a*q+b*q) - 6 + 3*t := by rw [← sum]; ring
      _ = _ := by rw [e,f]; ring
  have q3 := sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left nt)
  refine ⟨?_,q3,qr.symm.trans q3⟩
  calc
    _ = (p+q+q)-q-q := by ring
    _ = _ := by rw [e,q3]; ring

variable {G J : Type} [Group G] [Fintype J] [DecidableEq J]
    {A : G →* Matrix J J ℂ} {g : G} {t : ℝ}

/-- Trace and cubic relation with a nonintegral reciprocal-root sum. -/
structure Spectral (X : Matrix J J ℂ) (t : ℝ) : Prop where
  /-- Trace for thirty fixed coordinates and three copies of each reciprocal root. -/
  tr : X.trace = 30 + 3*(t : ℂ)
  /-- The monic cubic with roots one and the reciprocal pair annihilates the matrix. -/
  annihilate : cubic X (t : ℂ)
  /-- The sum of the reciprocal roots is not an algebraic integer. -/
  nonintegral : ¬ IsIntegral ℤ (t : ℂ)

/-- Orthogonality and ranks of the three components of the circle action. -/
structure Sizes (s : Orbit A g) : Prop where
  /-- The components are mutually orthogonal projections. -/
  pieces : Pieces s.fixed s.pos s.neg
  /-- The fixed subspace has dimension thirty. -/
  fixed : s.fixed.trace = 30
  /-- The forward rotating subspace has dimension three. -/
  pos : s.pos.trace = 3
  /-- The backward rotating subspace has dimension three. -/
  neg : s.neg.trace = 3

private theorem inv_trace (hx : star (A g) * A g = 1)
    (tr : (A g).trace = 30 + 3*(t : ℂ)) : (A (g⁻¹)).trace = 30 + 3*(t : ℂ) := by
  have e : star (A g) = A (g⁻¹) := by
    calc
      _ = star (A g) * (A g * A (g⁻¹)) := by
        rw [← map_mul A g (g⁻¹),mul_inv_cancel,map_one,mul_one]
      _ = _ := by rw [← mul_assoc,hx,one_mul]
  rw [← e,adjoint_trace tr,tr]

theorem spectrum (n : Fintype.card J = 36) (hx : star (A g) * A g = 1)
    (h : Spectral (A g) t) : ∃ s : Orbit A g, Sizes s := by
  obtain ⟨lo,hi⟩ := interval hx n h.tr h.annihilate h.nonintegral
  obtain ⟨θ,free,sum,sep⟩ := phase_data t lo.le hi.le h.nonintegral
  have ht : (2 : ℂ) - (t : ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    have k := congrArg Complex.re e
    norm_num at k
    exact (ne_of_gt hi) k
  let P := neutral (A g) (t : ℂ)
  let Q := upper (A g) P (phase θ) (phase (-θ))
  let s : Orbit A g := ⟨θ,free,P,Q,1-P-Q,by abel,
    neutral_fixed h.annihilate,
    upper_eigen h.annihilate ht sum (phase_inverse θ),
    lower_eigen h.annihilate ht sum (phase_inverse θ) sep⟩
  have e : s.fixed.trace + s.pos.trace + s.neg.trace = 36 := by
    rw [← Matrix.trace_add,← Matrix.trace_add,s.cover,Matrix.trace_one,n]
    norm_num
  have f := congrArg Matrix.trace s.forward
  have k := congrArg Matrix.trace s.backward
  simp only [Orbit.spin,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,
    neg_neg,h.tr,inv_trace hx h.tr] at f k
  obtain ⟨ep,eq,er⟩ := sizes sum sep ht e f k
  exact ⟨s,s.pieces hx sep,ep,eq,er⟩

end BHP9.Packing
end
