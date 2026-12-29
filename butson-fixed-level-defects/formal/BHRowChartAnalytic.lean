module

public import BHRowChartStatement

import BHRowChartRows
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Read one diagonal block in each outer row and remove its fixed phase.
The analytic recovery of the seed parameters then recovers all copies at
once, giving a left inverse to the derivative. -/

public section

noncomputable section

namespace BHRowChart

open Filter BHKarlsson BHT11Amplify
open BHPrintedPair.P8 (base)
open scoped Topology ComplexConjugate

variable {I : Type} [Fintype I] {K : Matrix I I ℂ} {F : Point → Seed}

private theorem component {A E B : Type} [Fintype A] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {x : E} {g : E → A → B} (h : AnalyticAt ℝ g x) (a : A) :
    AnalyticAt ℝ (fun y => g y a) x :=
  ((ContinuousLinearMap.proj a : (A → B) →L[ℝ] B).analyticAt _).comp h

private theorem analytic_family (K : Matrix I I ℂ) (hf : Chart false F) :
    AnalyticAt ℝ (family K F) 0 := by
  unfold family
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  have h : AnalyticAt ℝ (fun x : Parameters I => F (x i.1)) 0 :=
    hf.2.1.comp (f := fun x : Parameters I => x i.1) (x := 0)
      ((ContinuousLinearMap.proj i.1 : Parameters I →L[ℝ] Point).analyticAt 0)
  exact analyticAt_const.mul (component (component h i.2) j.2)

private theorem all_copies {P : Point → Prop} (h : ∀ᶠ t in 𝓝 0, P t) :
    ∀ᶠ x : Parameters I in 𝓝 0, ∀ i, P (x i) := by
  apply Filter.eventually_all.mpr
  intro i
  exact ((continuous_apply i).tendsto (0 : Parameters I)).eventually h

/-- Remove the constant phase from the diagonal block in the indicated row. -/
private def read (K : Matrix I I ℂ) (i : I) (Y : Entries I) : Seed :=
  fun a b => conj (K i i) * Y (i, a) (i, b)

private theorem read_family (hK : hadamard K) (i : I) (x : Parameters I) :
    read K i (family K F x) = F (x i) := by
  funext a b
  change conj (K i i) * (K i i * F (x i) a b) = _
  rw [← mul_assoc, mul_comm (conj _), hK.1, one_mul]

private theorem analytic_read (K : Matrix I I ℂ) (i : I) (Y : Entries I) :
    AnalyticAt ℝ (read K i) Y := by
  unfold read
  apply AnalyticAt.pi
  intro a
  apply AnalyticAt.pi
  intro b
  have h : AnalyticAt ℝ (id : Entries I → Entries I) Y := analyticAt_id
  exact analyticAt_const.mul (component (component h (i, a)) (i, b))

private theorem recovery (hK : hadamard K) (hf : Chart false F) :
    ∃ R : Entries I → Parameters I, AnalyticAt ℝ R (family K F 0) ∧
      ∀ᶠ x in 𝓝 0, R (family K F x) = x := by
  obtain ⟨R, hr, hi⟩ := hf.2.2.2.1
  refine ⟨fun Y i => R (read K i Y), ?_, ?_⟩
  · apply AnalyticAt.pi
    intro i
    have h : AnalyticAt ℝ R (read K i (family K F 0)) := by
      rw [read_family hK]
      change AnalyticAt ℝ R (F 0)
      rwa [hf.1]
    exact h.comp (analytic_read K i _)
  · filter_upwards [all_copies (I := I) hi] with x hx
    funext i
    rw [read_family hK]
    exact hx i

private theorem marked_family (hK : hadamard K) (hf : Chart false F) :
    ∀ᶠ x in 𝓝 0, hadamard (Matrix.of (family K F x)) ∧
      ∀ o : I, (∀ i, family K F x i (o, 0) = product K base i (o, 0)) ∧
        ∀ j, family K F x (o, 0) j = product K base (o, 0) j := by
  have orig := hf.2.2.1.self_of_nhds
  rw [hf.1] at orig
  filter_upwards [all_copies (I := I) hf.2.2.1] with x hx
  refine ⟨family_hadamard hK (fun i => (hx i).1), fun o => ⟨?_, ?_⟩⟩
  · rintro ⟨i, a⟩
    change K i o * F (x i) a 0 = K i o * base a 0
    rw [(hx i).2.1, orig.2.1]
  · rintro ⟨j, b⟩
    change K o j * F (x o) 0 b = K o j * base 0 b
    rw [(hx o).2.2.1, orig.2.2.1]

/-- The family is analytic at the tensor and its local analytic left inverse
makes the derivative injective. -/
theorem immersion (hK : hadamard K) (hf : Chart false F) : Immersion K F := by
  obtain ⟨R, hr, hi⟩ := recovery hK hf
  have ha := analytic_family K hf
  refine ⟨?_, ha, ?_, ⟨R, hr, hi⟩, marked_family hK hf⟩
  · apply Matrix.ext
    intro i j
    change K i.1 j.1 * F 0 i.2 j.2 = K i.1 j.1 * base i.2 j.2
    rw [hf.1]
  · have e : R ∘ family K F =ᶠ[𝓝 0] id := hi
    have d := e.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp 0 hr.differentiableAt ha.differentiableAt, fderiv_id] at d
    intro v w hv
    have left (x : Parameters I) :
        fderiv ℝ R (family K F 0) (fderiv ℝ (family K F) 0 x) = x :=
      DFunLike.congr_fun d x
    exact (left v).symm.trans ((congrArg _ hv).trans (left w))

end BHRowChart

end
