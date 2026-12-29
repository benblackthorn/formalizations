module

public import BHWholeGermStatement
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Entry moduli, row Gram and the two fixed axes, with their real differential. -/

public section

noncomputable section
namespace BHWholeGerm

open BHPrintedPair.P8 (base)
open scoped ComplexConjugate

/-- The constraint data, including redundant diagonal and conjugate equations. -/
abbrev Target := Seed × Seed × (Fin 6 → ℂ) × (Fin 6 → ℂ)

/-- Record the polynomial equations in the ambient entries. -/
@[expose] def equations (H : Seed) : Target :=
  ((fun i j => H i j * conj (H i j)), (fun i k => ∑ j, H i j * conj (H k j)),
    (fun i => H i 0), fun j => H 0 j)

/-- Every labelled solution has the same constraint data. -/
theorem equations_equal {Y Z : Seed} (hy : Solution Y) (hz : Solution Z) :
    equations Y = equations Z := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i j
    exact (hy.1.1 i j).trans (hz.1.1 i j).symm
  · funext i k
    by_cases eq : i = k
    · subst k
      exact (hy.1.2.1 i).trans (hz.1.2.1 i).symm
    · exact (hy.1.2.2 i k eq).trans (hz.1.2.2 i k eq).symm
  · funext i
    exact (hy.2.1 i).trans (hz.2.1 i).symm
  · funext j
    exact (hy.2.2 j).trans (hz.2.2 j).symm

private theorem entry (H : Seed) (i j : Fin 6) :
    AnalyticAt ℝ (fun K : Seed => K i j) H :=
  ((ContinuousLinearMap.proj j : (Fin 6 → ℂ) →L[ℝ] ℂ).analyticAt _).comp
    ((ContinuousLinearMap.proj i : Seed →L[ℝ] (Fin 6 → ℂ)).analyticAt H)

/-- Conjugation and finite sums preserve real analyticity of these equations. -/
theorem analytic_equations (H : Seed) : AnalyticAt ℝ equations H := by
  have term (i k j : Fin 6) :
      AnalyticAt ℝ (fun K : Seed => K i j * conj (K k j)) H :=
    (entry H i j).mul (Complex.conjCLE.toContinuousLinearMap.analyticAt _ |>.comp (entry H k j))
  unfold equations
  refine AnalyticAt.prod (.pi fun i => .pi fun j => term i i j)
    (.prod ?_ (.prod (.pi fun i => entry H i 0) (.pi fun j => entry H 0 j)))
  exact .pi fun i => .pi fun k => Finset.univ.analyticAt_fun_sum fun j _ => term i k j

private abbrev seed : Seed := base

private theorem line (X : Seed) : HasDerivAt (fun t : ℝ => seed + t • X) X 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const X).const_add seed

private def linearized (X : Seed) : Target :=
  ((fun i j => X i j * conj (base i j) + base i j * conj (X i j)),
    (fun i k => ∑ j, (X i j * conj (base k j) + base i j * conj (X k j))),
    (fun i => X i 0), fun j => X 0 j)

private theorem along (X : Seed) :
    HasDerivAt (fun t : ℝ => equations (seed + t • X)) (linearized X) 0 := by
  let L (t : ℝ) : Seed := seed + t • X
  have dL : HasDerivAt L X 0 := line X
  have d (i j : Fin 6) := hasDerivAt_pi.mp (hasDerivAt_pi.mp dL i) j
  have term (i k j : Fin 6) :
      HasDerivAt (fun t => L t i j * conj (L t k j))
        (X i j * conj (base k j) + base i j * conj (X k j)) 0 := by
    have h := (d i j).mul (d k j).star
    rw [show L 0 = seed by simp [L]] at h
    exact h
  unfold equations linearized
  refine HasDerivAt.prodMk (hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => term i i j)
    (.prodMk ?_ (.prodMk (hasDerivAt_pi.mpr fun i => d i 0) (hasDerivAt_pi.mpr fun j => d 0 j)))
  exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun k =>
    .fun_sum fun j _ => term i k j

/-- Vanishing first variation gives the entry, row and axis equations. -/
theorem kernel_equations (X : Seed) (hx : fderiv ℝ equations base X = 0) :
    (∀ i j, X i j * conj (base i j) + base i j * conj (X i j) = 0) ∧
    (∀ i k, (∑ j, (X i j * conj (base k j) + base i j * conj (X k j))) = 0) ∧
    (∀ i, X i 0 = 0) ∧ ∀ j, X 0 j = 0 := by
  have h : HasFDerivAt equations (fderiv ℝ equations base) (seed + (0 : ℝ) • X) := by
    rw [zero_smul, add_zero]
    exact (analytic_equations base).differentiableAt.hasFDerivAt
  have dx := h.comp_hasDerivAt 0 (line X)
  have zero : linearized X = 0 := ((along X).unique dx).trans hx
  exact ⟨fun i j => congrArg (fun y : Target => y.1 i j) zero,
    fun i k => congrArg (fun y : Target => y.2.1 i k) zero,
    fun i => congrArg (fun y : Target => y.2.2.1 i) zero,
    fun j => congrArg (fun y : Target => y.2.2.2 j) zero⟩

end BHWholeGerm
end
