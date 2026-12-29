module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Data.Matrix.Mul

import BHP9CircleHull

public section

/- The complementary subspace has eigenvalue one. Both nontrivial phases
   are locked to the same angular parameter on this whole representation. -/
noncomputable section
namespace BHP9.Packing
open scoped Real ComplexConjugate

/-- Point of the unit circle with argument `t` in radians. -/
@[expose] def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

theorem phase_zero : phase 0 = 1 := by
  rw [phase, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  unfold phase
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_neg (t : ℝ) : phase (-t) = conj (phase t) := by
  unfold phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, neg_mul, mul_neg]

theorem phase_period : phase (2*π) = 1 := by
  rw [phase, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]

theorem phase_cont : Continuous phase :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

variable {G J : Type} [Group G] [Fintype J] [DecidableEq J]

/-- Three components of a generator action with a conjugate pair of irrational rotations. -/
structure Orbit (A : G →* Matrix J J ℂ) (g : G) where
  /-- Rotation angle of the positive component. -/
  angle : ℝ
  /-- The angle is an irrational multiple of a full turn. -/
  free : Irrational (angle / (2*π))
  /-- Component on which the generator acts trivially. -/
  fixed : Matrix J J ℂ
  /-- Component carrying the phase at the chosen angle. -/
  pos : Matrix J J ℂ
  /-- Component carrying the reciprocal phase. -/
  neg : Matrix J J ℂ
  /-- The three components add to the identity on the whole representation. -/
  cover : fixed + pos + neg = 1
  /-- Left multiplication by the generator leaves the fixed component unchanged. -/
  steady : A g * fixed = fixed
  /-- The positive component picks up the forward phase. -/
  up : A g * pos = phase angle • pos
  /-- The negative component picks up the inverse phase. -/
  down : A g * neg = phase (-angle) • neg

namespace Orbit
variable {A : G →* Matrix J J ℂ} {g : G} (s : Orbit A g)

/-- Vary the angle continuously while keeping the three components fixed. -/
@[expose] def spin (t : ℝ) : Matrix J J ℂ := s.fixed + phase t • s.pos + phase (-t) • s.neg

theorem start : s.spin 0 = 1 := by
  rw [spin,neg_zero,phase_zero,one_smul,one_smul,s.cover]

theorem generator (t : ℝ) : A g * s.spin t = s.spin (s.angle+t) := by
  unfold spin
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    s.steady, s.up, s.down, smul_smul, smul_smul, phase_add,
    show -(s.angle+t) = -s.angle + -t by ring, phase_add, mul_comm (phase t), mul_comm (phase (-t))]

theorem finite_period (t : ℝ) : s.spin (2*π + t) = s.spin t := by
  unfold spin
  rw [phase_add, show -(2*π+t) = -(2*π) + -t by ring, phase_add, phase_neg (2*π), phase_period,
    map_one, one_mul, one_mul]

theorem spin_cont : Continuous s.spin := by
  apply continuous_matrix
  intro i j
  change Continuous (fun t => s.fixed i j + phase t * s.pos i j + phase (-t) * s.neg i j)
  exact (continuous_const.add (phase_cont.mul continuous_const)).add
    ((phase_cont.comp continuous_neg).mul continuous_const)

variable [TopologicalSpace G] [CompactSpace G]

theorem present (ca : ∀ i j, Continuous fun x => A x i j) (t : ℝ) :
    ∃ x : G, A x = s.spin t :=
  all_phases A ca s.spin s.spin_cont s.start
    (a := s.angle) (b := 2*π)
    ((mem_shifts A s.spin s.angle).2 ⟨g,s.generator⟩)
    ((mem_shifts A s.spin (2*π)).2 ⟨1,fun u => by rw [map_one,one_mul,s.finite_period]⟩)
    s.free t

end Orbit
end BHP9.Packing
end
