module

public import BHRamificationStatement

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

public section

noncomputable section

namespace BHRamification

open Filter BHWholeGerm
open scoped Topology

private theorem right_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] {f : E → E} {a : E}
    (hf : AnalyticAt ℝ f a) (hk : ∀ v, fderiv ℝ f a v = 0 → v = 0) :
    ∃ g : E → E, g (f a) = a ∧ AnalyticAt ℝ g (f a) ∧
      ∀ᶠ y in 𝓝 (f a), f (g y) = y := by
  have ker : (fderiv ℝ f a).toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot'.mpr hk
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ f a) ker
    (LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker)))
  have d : HasStrictFDerivAt f L.toContinuousLinearMap a := hf.hasStrictFDerivAt
  refine ⟨d.localInverse f L a, d.localInverse_apply_image, ?_, d.eventually_right_inverse⟩
  rcases hf with ⟨p,hp⟩
  apply ((d.toOpenPartialHomeomorph f).hasFPowerSeriesAt_symm
    (i := L) d.mem_toOpenPartialHomeomorph_source hp ?_).analyticAt
  apply (continuousMultilinearCurryFin1 ℝ E E).injective
  exact hp.fderiv_eq.symm.trans
    ((continuousMultilinearCurryFin1 ℝ E E).apply_symm_apply L.toContinuousLinearMap).symm

/-- Real analytic implicit roots for a scalar equation, allowing a complex
unknown when its partial derivative is complex linear. -/
theorem implicit_root {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
    [CompleteSpace K] [FiniteDimensional ℝ K] {f : Point × K → K} {a d : K}
    (hf : AnalyticAt ℝ f (0,a)) (hz : f (0,a) = 0)
    (hd : HasDerivAt (fun z => f (0,z)) d a) (hn : d ≠ 0) :
    ∃ y : Point → K, y 0 = a ∧ AnalyticAt ℝ y 0 ∧ ∀ᶠ v in 𝓝 0, f (v,y v) = 0 := by
  let g : Point × K → Point × K := fun p => (p.1, f p)
  have hg : AnalyticAt ℝ g (0,a) :=
    ((ContinuousLinearMap.fst ℝ Point K).analyticAt _).prod hf
  have hD := hf.hasStrictFDerivAt.hasFDerivAt
  have h1 := (hasFDerivAt_fst.prodMk hD).fderiv
  have h2 := (hD.comp a (hasFDerivAt_prodMk_right (0 : Point) a)).unique
    (hd.hasFDerivAt.restrictScalars ℝ)
  have hk : ∀ v, fderiv ℝ g (0,a) v = 0 → v = 0 := by
    rintro ⟨v,z⟩ h
    unfold g at h
    rw [h1] at h
    have hv : v = 0 := congrArg Prod.fst h
    subst v
    have h3 : (fderiv ℝ f (0,a)).comp (ContinuousLinearMap.inr ℝ Point K) z = 0 :=
      congrArg Prod.snd h
    rw [h2] at h3
    have hz' : z * d = 0 := h3
    rw [(mul_eq_zero.mp hz').resolve_right hn]
    rfl
  obtain ⟨G,G0,hG,hgG⟩ := right_inverse hg hk
  have e : g (0,a) = (0,0) := Prod.ext rfl hz
  rw [e] at G0 hG hgG
  have j : AnalyticAt ℝ (fun v : Point => (v,(0 : K))) 0 :=
    analyticAt_id.prod analyticAt_const
  refine ⟨fun v => (G (v,0)).2, congrArg Prod.snd G0,
    ((ContinuousLinearMap.snd ℝ Point K).analyticAt _).comp (hG.comp_of_eq j rfl), ?_⟩
  filter_upwards [j.continuousAt.tendsto.eventually hgG] with v hv
  have hfst : (G (v,0)).1 = v := congrArg Prod.fst hv
  have he : G (v,0) = (v,(G (v,0)).2) := Prod.ext hfst rfl
  exact (congrArg f he.symm).trans (congrArg Prod.snd hv)

end BHRamification
end
