module

public import BHRamificationAnalytic
public import Mathlib.Analysis.Complex.Trigonometric

public section

noncomputable section

namespace BHRamification

open BHWholeGerm (Point)
open Filter
open scoped Topology

/-- A unit phase in angle coordinates. -/
@[expose] def turn (θ : ℝ) := Complex.exp (Complex.I * (θ : ℂ))

/-- The first three angles are free. The last one is to be solved for. -/
@[expose] def phases (v : Point) (θ : ℝ) : Quad :=
  ![z0 0 * turn (v 0),z0 1 * turn (v 1),z0 2 * turn (v 2),-turn θ]

/-- The analytic square root of V taking the value w₀ at the seed. -/
@[expose] def w (z : Quad) := BHKarlsson.branch w0 (V z)

/-- Real coordinate of U divided by that square root. -/
@[expose] def lam (z : Quad) : ℝ := (U z / w z).re

/-- The horizontal product parametrized by the resolved angle. -/
@[expose] def productRoot (z : Quad) (τ : ℝ) := w z * turn τ

/-- The lift around the double root, including the reality assertion and the
discriminant identity on a full neighbourhood of τ = 0. -/
@[expose] def Lift (θ : Point → ℝ) : Prop :=
  θ 0 = 0 ∧ AnalyticAt ℝ θ 0 ∧
    ∀ᶠ v in 𝓝 (0 : Point), let z := phases v (θ v)
      let u := productRoot z (v 3)
      Torus z ∧ w z ^ 2 = V z ∧ (lam z : ℂ) = U z / w z ∧
      lam z = 2 * Real.cos (v 3) ∧ u ^ 2 - U z * u + V z = 0 ∧
      omega z = ((-4 * Real.sin (v 3) ^ 2 : ℝ) : ℂ)

end BHRamification
end
