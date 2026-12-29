module

public import BHC5LocalJacobian
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

public section

/-! Area change on both restricted chart sections, including a
displacement outside the chart. There is no all-space coordinate
translation and no assumption that a chart covers a component. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Butson.SheetMeasure.LocalVolume.Chart

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (c : Chart V G)

/-- Reference measure weighted by the chart Jacobian. -/
@[expose] def patch (m : Measure V) : Measure V :=
  m.withDensity (fun x => (c.j x : ℝ≥0∞))

/-- Parameters in `B` whose translated group points lie over `C`. -/
@[expose] def fromTo (g : G) (B C : Set V) : Set V :=
  ((fun x => g * c.ψ x) ⁻¹' (c.ψ '' C)) ∩ B

theorem exchange {B C : Set V} (sb : B ⊆ c.U) (sc : C ⊆ c.U)
    {g : G} {x : V} (hx : x ∈ c.fromTo g B C) :
    c.move g x ∈ c.fromTo g⁻¹ C B ∧ c.move g⁻¹ (c.move g x) = x := by
  have inp : g * c.ψ x ∈ c.ψ '' C := hx.1
  obtain ⟨y, hy, eq⟩ := inp
  have ey : c.move g x = y := by rw [move, ← eq, c.left y (sc hy)]
  have ex : g⁻¹ * c.ψ y = c.ψ x := by rw [eq, inv_mul_cancel_left]
  rw [ey]
  refine ⟨⟨⟨x, hx.2, ex.symm⟩, hy⟩, ?_⟩
  rw [move, ex, c.left x (sb hx.2)]

theorem exchanged {B C : Set V} (sb : B ⊆ c.U) (sc : C ⊆ c.U) (g : G) :
    c.move g '' c.fromTo g B C = c.fromTo g⁻¹ C B := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (c.exchange sb sc hx).1
  · intro y hy
    have h := c.exchange sc sb hy
    rw [inv_inv] at h
    exact ⟨c.move g⁻¹ y, h.1, h.2⟩

variable [FiniteDimensional ℝ V] [BorelSpace V] [ContinuousMul G] [MeasurableMul₂ G]

theorem overlap (m : Measure V) [Measure.IsAddHaarMeasure m]
    {B C : Set V} (sb : B ⊆ c.U) (sc : C ⊆ c.U)
    (mb : MeasurableSet B) (mc : MeasurableSet C)
    (ma : MeasurableSet (c.ψ '' B)) (my : MeasurableSet (c.ψ '' C)) (g : G) :
    c.patch m (c.fromTo g B C) = c.patch m (c.fromTo g⁻¹ C B) := by
  let E := c.fromTo g B C
  have me : MeasurableSet E :=
    ((show Measurable (fun x => g * c.ψ x) from measurable_const.mul c.meas) my).inter mb
  have mf : MeasurableSet (c.fromTo g⁻¹ C B) :=
    ((show Measurable (fun y => g⁻¹ * c.ψ y) from measurable_const.mul c.meas) ma).inter mc
  have target : ∀ x ∈ E, g * c.ψ x ∈ c.ψ '' c.U :=
    fun _ hx => Set.image_mono sc hx.1
  have inj : InjOn (c.move g) E := by
    intro x hx y hy eq
    exact (c.exchange sb sc hx).2.symm.trans
      ((congrArg (c.move g⁻¹) eq).trans (c.exchange sb sc hy).2)
  have der : ∀ x ∈ E, HasFDerivWithinAt (c.move g) (c.D g x) E x :=
    fun x hx => (c.diff g x (sb hx.2) (target x hx)).hasFDerivWithinAt
  unfold patch
  rw [withDensity_apply _ me, withDensity_apply _ mf, ← c.exchanged sb sc g,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul m me der inj]
  apply setLIntegral_congr_fun me
  intro x hx
  exact c.cocycle g x (sb hx.2) (target x hx)

end Butson.SheetMeasure.LocalVolume.Chart
end
