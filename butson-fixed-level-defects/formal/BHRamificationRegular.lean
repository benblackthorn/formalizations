module

public import BHRamificationBlocks

import BHRamificationFrame
import BHRamificationCubic

public section

noncomputable section

namespace BHRamification

open BHWholeGerm (Point)
open Filter
open scoped Topology ComplexConjugate

/-- Entrywise unit modulus at the base of a moving block. -/
@[expose] def UnitBlock (B : Block) : Prop := ∀ i j, B i j * conj (B i j) = 1

theorem unit_horizontal (h : seedTests) : UnitBlock (side z0 x0) := by
  rw [← h.2.1]
  exact fun i j => unit_entry seed_solution (pos false i) (pos true j)

theorem unit_vertical (h : seedTests) : UnitBlock (side (tr z0) p0) := by
  intro i j
  have eq := congrArg (fun B : Block => B j i) h.2.2.1
  change block _ _ _ j i = side (tr z0) p0 i j at eq
  rw [← eq]
  exact unit_entry seed_solution (pos true j) (pos false i)

private theorem sharp_ok {B : Block} (h : UnitBlock B) (d : B.det ≠ 0) :
    (sharp B).det ≠ 0 := by
  have e : sharp B = B.conjTranspose.transpose := by
    ext i j
    exact inv_eq_of_mul_eq_one_right (h i j)
  rw [e, Matrix.det_transpose, Matrix.det_conjTranspose]
  simpa using d

variable {Z : Point → Quad} {u : Point → ℂ} {X : Point → Triple}

theorem regular_near (h : AnalyticAt ℝ Z 0) (a : Torus (Z 0)) (k : AnalyticAt ℝ X 0)
    (t : SideTests (Z 0) (u 0) (X 0)) (b : UnitBlock (side (Z 0) (X 0)))
    (roots : ∀ᶠ v in 𝓝 0, ∀ j, cubic (Z v) (u v) (X v j) = 0) :
    ∀ᶠ v in 𝓝 0, SideRegular (Z v) (u v) (X v) := by
  let B := fun v => side (Z v) (X v)
  have AB : AnalyticBlock B := analytic_side h a k t.2.2.2.2.2.1
  have D : (B 0).det ≠ 0 := t.2.2.2.2.2.2
  have nonzero (i j : Fin 3) : B 0 i j ≠ 0 :=
    left_ne_zero_of_mul (by rw [show B 0 i j * conj (B 0 i j) = 1 from b i j]; exact one_ne_zero)
  have denoms : ∀ᶠ v in 𝓝 (0 : Point), ∀ j, den (Z v) (X v j) ≠ 0 := by
    apply eventually_all.mpr
    intro j
    exact (analytic_den a h (analyticAt_pi_iff.mp k j)).continuousAt.eventually_ne
      (t.2.2.2.2.2.1 j)
  have entries : ∀ᶠ v in 𝓝 (0 : Point), ∀ i j, B v i j ≠ 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (AB i j).continuousAt.eventually_ne (nonzero i j)
  filter_upwards [((analytic_delta a).comp h).continuousAt.eventually_ne t.2.2.1,
    ((analytic_c6 a).comp h).continuousAt.eventually_ne t.2.2.2.1, roots, denoms, entries,
    AB.det.continuousAt.eventually_ne D,
    (AB.sharp nonzero).det.continuousAt.eventually_ne (sharp_ok b D)] with v dh ch r d e f g
  exact ⟨dh,ch,labels_distinct f,r,d,e,f,g⟩

end BHRamification
end
