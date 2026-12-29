module

public import BHChartProjectionStatement
public import BHStraightStatement
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public section

noncomputable section

namespace BHKarlsson

open Filter
open BHPrintedPair.P8 (base atFirst)
open BHChartProjection (selected tangent)
open BHT11Amplify (hadamard)
open scoped Topology

/-- Real chart parameters at the origin. -/
abbrev Point := Fin 3 → ℝ

export BHPrintedPair.P8 (Seed)

/-- The two row orders, with false for the first chart. -/
@[expose] def rowOrder (c : Bool) : Fin 6 → Fin 6 :=
  if c then ![0,1,2,4,3,5] else ![0,1,2,3,4,5]

/-- The two column orders, mapping a new position to its original index. -/
@[expose] def colOrder (c : Bool) : Fin 6 → Fin 6 :=
  if c then ![0,3,1,4,2,5] else ![0,4,1,3,2,5]

/-- Adjacent pairs of indices in block order. -/
@[expose] def slot (u : Fin 3) (i : Fin 2) : Fin 6 :=
  ![![0,1],![2,3],![4,5]] u i

/-- One two-by-two block of the reordered matrix. -/
@[expose] def tile (c : Bool) (H : Seed) (u v : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => H (rowOrder c (slot u i)) (colOrder c (slot v j))

/-- The original dephasing, full Gram equations and nine Hadamard blocks. -/
@[expose] def Marked (c : Bool) (H : Seed) : Prop :=
  hadamard (Matrix.of H) ∧ (∀ i, H i 0 = 1) ∧ (∀ j, H 0 j = 1) ∧
    ∀ u v, hadamard (tile c H u v)

/-- The recovered central parameter Z₃* a Z₁* / 2. -/
@[expose] def coreA (c : Bool) (H : Seed) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • ((tile c H 1 0).conjTranspose * tile c H 1 1 *
    (tile c H 0 1).conjTranspose)

/-- The complementary parameter, with the fixed leading Fourier block. -/
@[expose] def coreB (c : Bool) (H : Seed) : Matrix (Fin 2) (Fin 2) ℂ :=
  -Matrix.of ![![1,1],![1,-1]] - coreA c H

/-- The two distinct tangent hyperplanes in original coordinates. -/
@[expose] def Plane (c : Bool) (X : Matrix (Fin 6) (Fin 6) ℝ) : Prop :=
  if c then X 1 1 = X 1 4 else X 1 4 = 0

/-- Angular derivative along a straight parameter line, entry by entry. -/
@[expose] def Velocity (F : Point → Seed) (v : Point)
    (X : Matrix (Fin 6) (Fin 6) ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun t : ℝ => F (t • v) i j)
    (Complex.I * base i j * (X i j : ℂ)) 0

/-- A real analytic immersion at the labelled seed admitting analytic parameter
    recovery, with precisely the indicated dephased velocities. -/
@[expose] def Chart (c : Bool) (F : Point → Seed) : Prop :=
  F 0 = base ∧ AnalyticAt ℝ F 0 ∧ (∀ᶠ t in 𝓝 0, Marked c (F t)) ∧
  (∃ R : Seed → Point, AnalyticAt ℝ R base ∧ ∀ᶠ t in 𝓝 0, R (F t) = t) ∧
  Function.Injective (fderiv ℝ F 0) ∧
  ∀ X, (∃ v, Velocity F v X) ↔ X ∈ atFirst Complex.ofRealHom base 0 ∧ Plane c X

/-- The four coordinate vectors as columns, in the printed order. -/
@[expose] def targets : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1,0,0,0], ![0,1,0,0],
    ![0,0,1,2 * Real.sqrt 2], ![0,0,0,2 * Real.sqrt 2]]

/-- The nondegenerate recovered parameters in the two block orders. -/
@[expose] def values : Prop :=
  ∀ c, (‖coreA c base 0 0‖ ^ 2, ‖coreB c base 0 0‖ ^ 2) =
    if c then (1 + Real.sqrt 2 / 2, 1 - Real.sqrt 2 / 2)
    else (1 - Real.sqrt 2 / 2, 1 + Real.sqrt 2 / 2)

/-- The two marked charts at the opening matrix and a basis of analytic path velocities.
    The last three remain independent modulo the straight line. -/
@[expose] def claim : Prop :=
  values ∧ targets.det = 2 * Real.sqrt 2 ∧
  ∃ F : Bool → Point → Seed, (∀ c, Chart c (F c)) ∧
  ∃ X : Fin 4 → Matrix (Fin 6) (Fin 6) ℝ,
    LinearIndependent ℝ X ∧ Submodule.span ℝ (Set.range X) = tangent ∧
    X 0 = BHStraight.speed ∧
    (∀ k j, X k (selected j).1 (selected j).2 = targets j k) ∧
    (∀ k, ∃ v : Point, let c := decide (k = 3)
      AnalyticAt ℝ (fun t : ℝ => F c (t • v)) 0 ∧
      (∀ᶠ t : ℝ in 𝓝 0, Marked c (F c (t • v))) ∧ Velocity (F c) v (X k)) ∧
    ∀ a : Fin 3 → ℝ, (∑ i, a i • X i.succ) ∈ Submodule.span ℝ {BHStraight.speed} → a = 0

end BHKarlsson
end
