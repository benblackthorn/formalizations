module

public import Cyc22L198Graph
public import Mathlib.Topology.Defs.Filter
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Data.Fintype.Option

public section

namespace RF.CyclicRootRoles.At22.Nearby
open MvPolynomial Filter
open scoped Topology
noncomputable section

/-- Split the actual parameter from all the other ambient variables. -/
@[expose] def splitPoint (t : ℂ) (u : Option Slot → ℂ) : MovingSlot → ℂ
  | none => t
  | some j => u j

private abbrev Vertical := Option Slot → ℂ

private def firstCoord : ℂ × Vertical →L[ℂ] ℂ :=
  ContinuousLinearMap.fst ℂ ℂ Vertical

private def secondCoord (j : Option Slot) : ℂ × Vertical →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℂ ℂ Vertical)

private theorem eval_split_analytic (p : Ambient) (u : ℂ × Vertical) :
    AnalyticAt ℂ (fun v : ℂ × Vertical => eval (splitPoint v.1 v.2) p) u := by
  change AnalyticAt ℂ (fun v : ℂ × Vertical => aeval (splitPoint v.1 v.2) p) u
  refine AnalyticAt.aeval_mvPolynomial ?_ p
  intro j
  cases j with
  | none => exact firstCoord.analyticAt u
  | some j => exact (secondCoord j).analyticAt u

/-- Strict product-domain IFT on the actual chosen polynomial rows.
    The vertical derivative and its inverse are computed, not assumed. -/
theorem chosen_rows_implicit (z : Pair) (s b : Option Slot → Ambient)
    (hs : ∀ j, eval (evaluateAt z) (s j) ≠ 0) :
    let p : Option Slot → ℂ := fun j => evaluateAt z (.some j)
    let W : ℂ × (Option Slot → ℂ) → (Option Slot → ℂ) := fun v j =>
      eval (splitPoint v.1 v.2)
        (s j * (X (.some j) - C (p j)) - epsVar * b j)
    ∃ ψ : ℂ → (Option Slot → ℂ),
      ψ 0 = p ∧ Tendsto ψ (𝓝 0) (𝓝 p) ∧
      (∀ᶠ t in 𝓝 0, W (t, ψ t) = 0) ∧
      ∀ᶠ v in 𝓝 ((0 : ℂ), p), W v = 0 ↔ ψ v.1 = v.2 := by
  classical
  let p : Vertical := fun j => evaluateAt z (.some j)
  let u : ℂ × Vertical := (0, p)
  let W (v : ℂ × Vertical) (j : Option Slot) :=
    eval (splitPoint v.1 v.2)
      (s j * (X (.some j) - C (p j)) - epsVar * b j)
  let a (j : Option Slot) := eval (evaluateAt z) (s j)
  let c (j : Option Slot) := eval (evaluateAt z) (b j)
  let D : ℂ × Vertical →L[ℂ] Vertical :=
    ContinuousLinearMap.pi (fun j => a j • secondCoord j - c j • firstCoord)
  have center : splitPoint u.1 u.2 = evaluateAt z := by
    funext j
    cases j <;> rfl
  have formula (v : ℂ × Vertical) (j : Option Slot) :
      W v j = eval (splitPoint v.1 v.2) (s j) * (v.2 j - p j) -
        v.1 * eval (splitPoint v.1 v.2) (b j) := by
    dsimp only [W]
    rw [map_sub, map_mul, map_sub, eval_X, eval_C, map_mul, epsVar, eval_X]; rfl
  have zero : W u = 0 := by
    funext j
    rw [formula]
    change _ * (p j - p j) - 0 * _ = 0
    rw [sub_self, mul_zero, zero_mul, sub_zero]
  have strict : HasStrictFDerivAt W D u := by
    apply hasStrictFDerivAt_pi.mpr
    intro j
    have d₁ := (eval_split_analytic (s j) u).hasStrictFDerivAt.mul
      (((secondCoord j).hasStrictFDerivAt (x := u)).sub_const (p j))
    have d₂ := (firstCoord.hasStrictFDerivAt (x := u)).mul
      (eval_split_analytic (b j) u).hasStrictFDerivAt
    have dd := d₁.sub d₂
    have fc : (secondCoord j) u - p j = 0 := sub_self _
    have tc : firstCoord u = 0 := rfl
    have h0 (l : ℂ × Vertical →L[ℂ] ℂ) : (0 : ℂ) • l = 0 := zero_smul ℂ l
    simp only [fc, tc, center, h0, add_zero, zero_add] at dd
    have fun_eq : (fun v : ℂ × Vertical =>
        eval (splitPoint v.1 v.2) (s j) * ((secondCoord j) v - p j) -
          firstCoord v * eval (splitPoint v.1 v.2) (b j)) = fun v => W v j :=
      funext fun v => (formula v j).symm
    rw [← fun_eq]
    exact dd
  let inverse : Vertical →L[ℂ] Vertical :=
    ContinuousLinearMap.pi (fun j => (a j)⁻¹ • ContinuousLinearMap.proj j)
  have inv : (D ∘L ContinuousLinearMap.inr ℂ ℂ Vertical).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := inverse)
    · apply ContinuousLinearMap.ext
      intro v
      funext j
      change a j * ((a j)⁻¹ * v j) - c j * 0 = v j
      rw [mul_zero, sub_zero, ← mul_assoc, mul_inv_cancel₀ (hs j), one_mul]
    apply ContinuousLinearMap.ext
    intro v
    funext j
    change (a j)⁻¹ * (a j * v j - c j * 0) = v j
    rw [mul_zero, sub_zero, ← mul_assoc, inv_mul_cancel₀ (hs j), one_mul]
  let ψ := strict.implicitFunctionOfProdDomain inv
  have local_eq := strict.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv
  have center_eq : ψ 0 = p := local_eq.self_of_nhds.mp rfl
  refine ⟨ψ, center_eq, strict.tendsto_implicitFunctionOfProdDomain inv, ?_, ?_⟩
  · exact (strict.eventually_apply_implicitFunctionOfProdDomain inv).mono
      (fun _ h => h.trans zero)
  exact local_eq.mono fun v hv => by rwa [zero] at hv

end
end RF.CyclicRootRoles.At22.Nearby
