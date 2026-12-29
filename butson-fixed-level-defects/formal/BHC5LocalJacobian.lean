module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Basic.ENNReal.Real

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr

public section

/-! A local left-translation chart. Its only volume data are regularity of
the absolute determinant at the inverse displacement; no invariant-density
law or identity between two measures is assumed. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal
namespace Butson.SheetMeasure.LocalVolume

/-- Coordinates near the identity with differentials for translated charts and a local density. -/
structure Chart (V G : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [Group G] [TopologicalSpace G] [MeasurableSpace G] where
  /-- Parameter domain on which the inverse and translation rules hold. -/
  U : Set V
  /-- Every parameter in the chart domain has an open neighborhood there. -/
  op : IsOpen U
  /-- The parameter domain contains the origin. -/
  zero : (0 : V) ∈ U
  /-- Parametrize the part of the group near the identity by vectors near zero. -/
  ψ : V → G
  /-- Read group elements in local coordinates. -/
  φ : G → V
  /-- The origin represents the group identity. -/
  base : ψ 0 = 1
  /-- The coordinate map recovers each parameter in the chart domain. -/
  left : ∀ x ∈ U, φ (ψ x) = x
  /-- The parametrization is measurable on the entire parameter space. -/
  meas : Measurable ψ
  /-- The parametrization is continuous at each point of the domain. -/
  cont : ∀ x ∈ U, ContinuousAt ψ x
  /-- Open subsets of the domain map to open subsets of the group. -/
  opens : ∀ B ⊆ U, IsOpen B → IsOpen (ψ '' B)
  /-- Differential of left translation expressed in chart coordinates. -/
  D : G → V → (V →L[ℝ] V)
  /-- The specified differential holds wherever the translated point is in the chart. -/
  diff : ∀ g x, x ∈ U → g * ψ x ∈ ψ '' U →
    HasFDerivAt (fun y => φ (g * ψ y)) (D g x) x
  /-- Nonnegative local density obtained from translation to the identity. -/
  j : V → ℝ≥0
  /-- The density is the absolute determinant of translation back to the origin. -/
  defined : ∀ x ∈ U, (j x : ℝ) = |(D (ψ x)⁻¹ x).det|
  /-- The density is measurable for integration in coordinates. -/
  mj : Measurable j
  /-- The density varies continuously at the origin. -/
  cj : ContinuousAt j 0

namespace Chart
variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (c : Chart V G)

/-- Left multiplication by `g` expressed in chart coordinates. -/
@[expose] def move (g : G) (x : V) : V := c.φ (g * c.ψ x)

theorem one : (1 : G) ∈ c.ψ '' c.U := ⟨0, c.zero, c.base⟩

theorem recover {g : G} {x : V} (h : g * c.ψ x ∈ c.ψ '' c.U) :
    c.move g x ∈ c.U ∧ c.ψ (c.move g x) = g * c.ψ x := by
  obtain ⟨z, hz, eq⟩ := h
  have e : c.move g x = z := by rw [move, ← eq, c.left z hz]
  rw [e]
  exact ⟨hz, eq⟩

theorem jac_zero : c.j 0 = 1 := by
  have h := c.diff 1 0 c.zero (by rw [one_mul]; exact ⟨0, c.zero, rfl⟩)
  have ider : HasFDerivAt (id : V → V) (c.D 1 0) 0 := by
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [c.op.mem_nhds c.zero] with y hy
    change y = c.φ (1 * c.ψ y)
    rw [one_mul, c.left y hy]
  have eq := ider.unique (hasFDerivAt_id (𝕜 := ℝ) (0 : V))
  have hid : (ContinuousLinearMap.id ℝ V).det = 1 :=
    LinearMap.det_id (M := V) (A := ℝ)
  apply NNReal.eq
  change (c.j 0 : ℝ) = 1
  rw [c.defined 0 c.zero, c.base, inv_one, eq, hid, abs_one]

variable [ContinuousMul G]

/-- The displacement g is arbitrary. Only source and target have to
lie in the patch; the intermediate coordinate is tracked explicitly. -/
theorem chain (g : G) (x : V) (hx : x ∈ c.U) (hy : g * c.ψ x ∈ c.ψ '' c.U) :
    c.D (c.ψ x)⁻¹ x = (c.D (c.ψ (c.move g x))⁻¹ (c.move g x)).comp (c.D g x) := by
  let z := c.move g x
  let a := (c.ψ z)⁻¹
  have hz : z ∈ c.U ∧ c.ψ z = g * c.ψ x := c.recover hy
  have prod : a * g = (c.ψ x)⁻¹ := by
    dsimp only [a]
    rw [hz.2, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have dx := c.diff (c.ψ x)⁻¹ x hx (by rw [inv_mul_cancel]; exact c.one)
  have dz := c.diff a z hz.1 (by dsimp only [a]; rw [inv_mul_cancel]; exact c.one)
  have dg := c.diff g x hx hy
  have tr : ContinuousAt (fun y => g * c.ψ y) x := continuousAt_const.mul (c.cont x hx)
  have near : ∀ᶠ y in 𝓝 x, g * c.ψ y ∈ c.ψ '' c.U :=
    tr ((c.opens c.U subset_rfl c.op).mem_nhds hy)
  have comp : HasFDerivAt (c.move a ∘ c.move g) ((c.D a z).comp (c.D g x)) x :=
    dz.comp x dg
  apply dx.unique
  refine comp.congr_of_eventuallyEq ?_
  filter_upwards [near] with y hy'
  change c.φ ((c.ψ x)⁻¹ * c.ψ y) = c.φ (a * c.ψ (c.move g y))
  rw [(c.recover hy').2, ← mul_assoc, prod]

theorem cocycle (g : G) (x : V) (hx : x ∈ c.U) (hy : g * c.ψ x ∈ c.ψ '' c.U) :
    (c.j x : ℝ≥0∞) = ENNReal.ofReal |(c.D g x).det| * (c.j (c.move g x) : ℝ≥0∞) := by
  let z := c.move g x
  have hz : z ∈ c.U := (c.recover hy).1
  let L := c.D (c.ψ z)⁻¹ z
  have det : (L.comp (c.D g x)).det = L.det * (c.D g x).det :=
    LinearMap.det_comp L.toLinearMap (c.D g x).toLinearMap
  have e : (c.j x : ℝ) = |(c.D g x).det| * (c.j z : ℝ) := by
    rw [c.defined x hx, c.defined z hz, c.chain g x hx hy]
    change |(L.comp (c.D g x)).det| = |(c.D g x).det| * |L.det|
    rw [det, abs_mul, mul_comm]
  simpa only [ENNReal.ofReal_mul (abs_nonneg (c.D g x).det), ENNReal.ofReal_coe_nnreal]
    using congrArg ENNReal.ofReal e

end Chart
end Butson.SheetMeasure.LocalVolume
end
