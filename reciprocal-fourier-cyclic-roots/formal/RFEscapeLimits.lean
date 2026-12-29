module

public import RFEscapeProjection
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Analysis.Normed.Module.FiniteDimension

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module Filter Topology

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] (L : I → Module.Dual ℂ E)
  {Λ : Type*} {l : Filter Λ} {w : I → ℂ} {η : Λ → I → ℂ}
  {u : E} {z : Λ → E}

/-- Chart-independent convergence of the original labelled data.
The net may be arbitrary and only eventually critical. -/
structure Approach (w : I → ℂ) (u : E) (l : Filter Λ)
    (η : Λ → I → ℂ) (z : Λ → E) : Prop where
  weight : ∀ i, Tendsto (fun k => η k i) l (𝓝 (w i))
  point : ∀ f : Dual ℂ E, Tendsto (fun k => f (z k)) l (𝓝 (f u))
  solution : ∀ᶠ k in l, Ordinary L (z k) ∧ logForm L (η k) (z k) = 0

omit [DecidableEq I] in
theorem of_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (M : I → Dual ℂ V) {v : V} {y : Λ → V}
    (hw : Tendsto η l (𝓝 w)) (hy : Tendsto y l (𝓝 v))
    (h : ∀ᶠ k in l, Ordinary M (y k) ∧ logForm M (η k) (y k) = 0) :
    Approach M w v l η y := by
  refine ⟨tendsto_pi_nhds.mp hw, ?_, h⟩
  exact fun f => (f.continuous_of_finiteDimensional.tendsto v).comp hy

omit [FiniteDimensional ℂ E] in
theorem exterior_limit {R : Finset I} (hr : Incident L u R) (h : Approach L w u l η z)
    (p : Dual ℂ E →ₗ[ℂ] Dual ℂ E) :
    Tendsto (fun k => ∑ i ∈ Rᶜ, projectionTerm L p u (z k) (η k) i) l (𝓝 0) := by
  have ht (i : I) (hi : i ∈ Rᶜ) :
      Tendsto (fun k => projectionTerm L p u (z k) (η k) i) l (𝓝 0) := by
    have hn := mt (hr i).mp (Finset.mem_compl.mp hi)
    have hg : Tendsto
        (fun k => (η k i / L i (z k)) * (p (L i) (z k) - p (L i) u)) l
        (𝓝 ((w i / L i u) * (p (L i) u - p (L i) u))) :=
      ((h.weight i).div (h.point (L i)) hn).mul ((h.point (p (L i))).sub tendsto_const_nhds)
    simpa only [projectionTerm, map_sub, sub_self, mul_zero] using hg
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum (f := fun i k => projectionTerm L p u (z k) (η k) i)
      (a := fun _ => (0 : ℂ)) Rᶜ ht)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
