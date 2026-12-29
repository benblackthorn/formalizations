module

public import BHP9CubicTrace
public import Mathlib.Analysis.Complex.Circle

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Topology.Separation.Hausdorff

public section

/- At fixed vectors both incommensurate periods are tested on a single vector,
   not on a projected coordinate. Left multiplication rotates the integration
   variable, while right multiplication fixes the vector. -/
noncomputable section
namespace BHP9.Packing
open scoped Real ComplexConjugate

/-- Additive subgroup of translations preserving the given function. -/
private def periods {Y : Type} (f : ℝ → Y) : AddSubgroup ℝ where
  carrier := {a | ∀ t, f (a+t) = f t}
  zero_mem' := fun t => by rw [zero_add]
  add_mem' := by
    intro a b ha hb t
    change ∀ x, f (a+x) = f x at ha
    change ∀ x, f (b+x) = f x at hb
    rw [add_assoc,ha,hb]
  neg_mem' := by
    intro a ha t
    change ∀ x, f (a+x) = f x at ha
    have e := ha (-a+t)
    rw [← add_assoc,add_neg_cancel,zero_add] at e
    exact e.symm

private theorem two_periods {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (f : ℝ → Y) (cf : Continuous f) {a b : ℝ} (i : Irrational (a / b))
    (p : ∀ t, f (a+t) = f t) (q : ∀ t, f (b+t) = f t) (t : ℝ) :
    f t = f 0 := by
  have sub : AddSubgroup.closure ({a,b} : Set ℝ) ≤ periods f := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    rcases hx with h | h
    · change x = a at h
      rw [h]
      exact p
    · change x = b at h
      rw [h]
      exact q
  have inc : (AddSubgroup.closure ({a,b} : Set ℝ) : Set ℝ) ⊆ {x | f x = f 0} := by
    intro x hx
    have h : ∀ y, f (x+y) = f y := sub hx
    have e := h 0
    rw [add_zero] at e
    exact e
  have h := closure_minimal inc (isClosed_eq cf continuous_const)
  rw [dense_iff_closure_eq.mp (dense_addSubgroupClosure_pair_iff.mpr i)] at h
  exact h (Set.mem_univ t)

namespace Orbit
variable {G J : Type} [Group G] [Fintype J] [DecidableEq J]
    {A : G →* Matrix J J ℂ} {g : G} (s : Orbit A g)

/-- Circle action multiplying the two rotating components by conjugate phases. -/
@[expose] def wheel (z : Circle) : Matrix J J ℂ :=
  s.fixed + (z : ℂ) • s.pos + conj (z : ℂ) • s.neg

theorem wheel_cont : Continuous s.wheel := by
  have co : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtypeVal
  apply continuous_matrix
  intro i j
  change Continuous (fun z : Circle => s.fixed i j + (z : ℂ) * s.pos i j +
    conj (z : ℂ) * s.neg i j)
  exact (continuous_const.add (co.mul continuous_const)).add
    ((Complex.continuous_conj.comp co).mul continuous_const)

theorem wheel_exp (t : ℝ) : s.wheel (Circle.exp t) = s.spin t := by
  rw [wheel,spin,phase_neg,Circle.coe_exp]
  rfl

theorem wheel_step (z : Circle) : A g * s.wheel z = s.wheel (z * Circle.exp s.angle) := by
  obtain ⟨t,rfl⟩ := Circle.exp_surjective z
  rw [← Circle.exp_add, wheel_exp,wheel_exp,s.generator,add_comm]

theorem star_spin (hs : Sizes s) (t : ℝ) : star (s.spin t) = s.spin (-t) := by
  have h (x : ℝ) (Z : Matrix J J ℂ) (hz : star Z = Z) :
      star (phase x • Z) = phase (-x) • Z := by
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_smul,
      ← Matrix.star_eq_conjTranspose,hz,Complex.star_def,phase_neg]
  unfold spin
  rw [star_add,star_add,hs.pieces.fixed.1,h _ _ hs.pieces.pos.1,h _ _ hs.pieces.neg.1]

theorem right_step (hs : Sizes s) (hx : star (A g) * A g = 1) (t : ℝ) :
    s.spin (s.angle+t) = s.spin t * A g := by
  have h := congrArg star (s.generator (-(s.angle+t)))
  rw [star_mul,star_spin s hs,star_spin s hs,neg_neg,
    show -(s.angle + -(s.angle+t)) = t by ring] at h
  rw [← h, mul_assoc, hx, mul_one]

theorem wheel_fixed {Y : Type} [Fintype Y] [DecidableEq Y]
    (hs : Sizes s) (hx : star (A g) * A g = 1)
    (D : Matrix J J ℂ →* Matrix Y Y ℂ) (cd : Continuous D)
    (v : Y → ℂ) (hv : (D (A g)).mulVec v = v) (z : Circle) :
    (D (s.wheel z)).mulVec v = v := by
  let f := fun t => (D (s.spin t)).mulVec v
  have cf : Continuous f :=
    (cd.comp s.spin_cont).matrix_mulVec (B := fun _ => v) continuous_const
  obtain ⟨t,rfl⟩ := Circle.exp_surjective z
  rw [s.wheel_exp]
  have e : f t = f 0 := by
    refine two_periods f cf s.free ?_ ?_ t
    · intro x
      unfold f
      rw [s.right_step hs hx,map_mul,← Matrix.mulVec_mulVec,hv]
    · intro x
      unfold f
      rw [s.finite_period]
  unfold f at e
  rwa [s.start,map_one,Matrix.one_mulVec] at e

end Orbit
end BHP9.Packing
end
