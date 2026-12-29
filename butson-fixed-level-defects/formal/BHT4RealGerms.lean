module

public import BHT4MatrixJet
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Neighborhoods

public section

/- A real subspace of actual matrix velocities, defined by germs at 0.
   The domain may depend on the velocity. No chart is an input. -/
namespace BHT4Block.Physical

open Filter
open scoped Topology

private theorem rescale (r : ℝ) : HasDerivAt (fun t : ℝ => r*t) r 0 := by
  simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul r

/-- Velocities of matrix curves through the identity lying locally in the image. -/
def germs (H : Subgroup Full) : Submodule ℝ Space where
  carrier := {X | ∃ x : ℝ → Space, x 0 = 1 ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), x t ∈ carrier H) ∧ Jet x X}
  zero_mem' := by
    refine ⟨fun _ => 1, rfl, ?_, Jet.constant 1⟩
    exact Eventually.of_forall (fun _ => ⟨1,H.one_mem,rfl⟩)
  add_mem' := by
    rintro X Y ⟨x,b,m,hx⟩ ⟨y,c,n,hy⟩
    refine ⟨fun t => x t * y t, ?_, ?_, ?_⟩
    · simp only [b,c,one_mul]
    · exact (m.and n).mono fun _ h => mul_mem H _ h.1 _ h.2
    · simpa only [b,c,mul_one,one_mul] using hx.product hy
  smul_mem' := by
    rintro r X ⟨x,b,m,hx⟩
    have near := (rescale r).continuousAt
    change Tendsto (fun t : ℝ => r*t) (𝓝 0) (𝓝 (r*0)) at near
    rw [mul_zero] at near
    refine ⟨fun t => x (r*t), ?_, near.eventually m, ?_⟩
    · simp only [mul_zero,b]
    · unfold Jet at hx ⊢
      exact HasDerivAt.scomp_of_eq (x := (0 : ℝ)) hx (rescale r) (mul_zero r).symm

theorem mem_germs {H : Subgroup Full} {X : Space} :
    X ∈ germs H ↔ ∃ x : ℝ → Space, x 0 = 1 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), x t ∈ carrier H) ∧ Jet x X := Iff.rfl

theorem germs_closed (H : Subgroup Full) : IsClosed (germs H : Set Space) := by
  let : FiniteDimensional ℝ Space := FiniteDimensional.trans ℝ ℂ Space
  exact (germs H).isClosed_of_finiteDimensional

theorem velocity_mem {H : Subgroup Full} {X : Space}
    (hx : Velocity.IsVelocity (connectedComponentIn (carrier H) 1) X) :
    X ∈ germs H := by
  obtain ⟨γ,b,_,inside,diff⟩ := hx
  refine ⟨γ,b,Eventually.of_forall
    (fun t => connectedComponentIn_subset _ _ (inside t)),?_⟩
  unfold Jet
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  exact diff i j

theorem germ_slope {H : Subgroup Full} {f : ℝ → Space} {Z : Space}
    (m : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ germs H) (d : Jet f Z) : Z ∈ germs H := by
  have unflatten : Continuous (fun q : Entries => (Matrix.of q : Space)) := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply j).comp (continuous_apply i)
  have closed : IsClosed {q : Entries | Matrix.of q ∈ germs H} :=
    (germs_closed H).preimage unflatten
  unfold Jet at d
  change flat Z ∈ {q : Entries | Matrix.of q ∈ germs H}
  apply closed.mem_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.mp d)
  -- The slope tends along real t ≠ 0. Its membership uses only the
  -- real scalar t⁻¹ acting on the difference of two members.
  have pair : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t ∈ germs H :=
    m.filter_mono nhdsWithin_le_nhds
  refine pair.mono ?_
  intro t ht
  change (t⁻¹ : ℝ) • (f (0+t) - f 0) ∈ germs H
  rw [zero_add]
  exact (germs H).smul_mem _ ((germs H).sub_mem ht m.self_of_nhds)

end BHT4Block.Physical
