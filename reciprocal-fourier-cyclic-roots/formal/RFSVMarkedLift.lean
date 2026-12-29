module

public import RFSVMarkedLiftDerivative
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Constructions.SumProd

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Local in the complex topology. No lift in the polynomial base is required. -/
theorem lift_marked_idempotent
    (μ : ℂ → E →L[ℂ] E →L[ℂ] E) (dμ : ℂ →L[ℂ] E →L[ℂ] E →L[ℂ] E)
    (hd : HasStrictFDerivAt μ dμ 0) (b : E) (hb : μ 0 b b = b)
    (hc : ∀ x y, μ 0 x y = μ 0 y x)
    (ha : ∀ x y z, μ 0 (μ 0 x y) z = μ 0 x (μ 0 y z)) :
    ∃ c : ℂ → E, c 0 = b ∧ ContinuousAt c 0 ∧
      ContinuousAt (fun ε => μ ε (c ε)) 0 ∧
      ∀ᶠ ε : ℂ in 𝓝 0, μ ε (c ε) (c ε) = c ε := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let F : ℂ × E → ℂ × E := fun z => (z.1, μ z.1 z.2 z.2 - z.2)
  obtain ⟨L, hL⟩ := invertible_vertical_derivative μ dμ hd b hb hc ha
  change HasStrictFDerivAt F (L : (ℂ × E) →L[ℂ] (ℂ × E)) (0, b) at hL
  let G := hL.localInverse F L ((0 : ℂ), b)
  let c : ℂ → E := fun ε => (G (ε, 0)).2
  have hf : F (0, b) = (0, 0) := by simp only [F, hb, sub_self]
  have hg : G (0, 0) = (0, b) := by
    rw [← hf]
    exact hL.localInverse_apply_image
  have hcb : c 0 = b := congrArg Prod.snd hg
  have hline : Tendsto (fun ε : ℂ => (ε, (0 : E))) (𝓝 0) (𝓝 (F (0, b))) := by
    rw [hf]
    exact tendsto_id.prodMk_nhds tendsto_const_nhds
  have hc' : ContinuousAt c 0 := by
    change Tendsto c (𝓝 0) (𝓝 (c 0))
    rw [hcb]
    exact (hL.localInverse_tendsto.comp hline).snd_nhds
  have hmul : ContinuousAt (fun ε => μ ε (c ε)) 0 := hd.continuousAt.clm_apply hc'
  refine ⟨c, hcb, hc', hmul, ?_⟩
  apply (hline.eventually hL.eventually_right_inverse).mono
  intro ε hε
  change F (G (ε, 0)) = (ε, 0) at hε
  have hfirst : (G (ε, 0)).1 = ε := congrArg Prod.fst hε
  have hs : μ (G (ε, 0)).1 (c ε) (c ε) - c ε = 0 := congrArg Prod.snd hε
  rw [hfirst] at hs
  exact sub_eq_zero.mp hs

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
