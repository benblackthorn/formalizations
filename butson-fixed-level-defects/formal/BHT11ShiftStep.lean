module

public import BHT11ShiftFrequency

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/-! For D = 0 the flow is the permutation pullback on the positive
x-frequency coefficients. The same basis tests all allowed units. -/
noncomputable section
open Butson.SheetMeasure Butson.FourierLetter
namespace Butson.ShiftChart.Frequency

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable {ξ : ℂ}

private theorem inner_sum (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (u : (ZMod ℓ)ˣ) (f : VAt ℓ) (s t i j x : ZMod ℓ) :
    (∑ y : ZMod ℓ, tone ξ (u.val * skew π (fun _ _ => 0) s t i j x y) *
      basis hz f t j y) = (ℓ : ℂ) *
        (tone ξ (1 * x * address π u s i t) * f t j (address π u s j t)) := by
  have inv := Partial.undo hz (-1 : ZMod ℓ) (by simp) (f t j) (address π u s j t)
  rw [neg_neg] at inv
  calc
    _ = tone ξ (1 * x * address π u s i t) *
        Partial.transform ξ (-1) (Partial.transform ξ 1 (f t j)) (address π u s j t) := by
      change _ = tone ξ (1 * x * address π u s i t) *
        ∑ y : ZMod ℓ, tone ξ (-1 * address π u s j t * y) * basis hz f t j y
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [← mul_assoc, ← tone_add hz]
      apply congrArg (fun z : ZMod ℓ => tone ξ z * basis hz f t j y)
      change u.val * skew π (fun _ _ => 0) s t i j x y =
        1 * x * (u.val * (π i t - π i s)) + -1 * (u.val * (π j t - π j s)) * y
      unfold skew
      ring
    _ = _ := by
      rw [inv]
      ring

theorem through (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (u : (ZMod ℓ)ˣ) (h : ZMod ℓ) (f : VAt ℓ) :
    flow ξ π (fun _ _ => 0) u h (basis hz f) = basis hz (step π u h f) := by
  funext s i x
  let j := i + u.inv * h
  change (ℓ : ℂ)⁻¹ * (∑ t : ZMod ℓ, ∑ y : ZMod ℓ,
    tone ξ (u.val * skew π (fun _ _ => 0) s t i j x y) * basis hz f t j y) =
    ∑ q : ZMod ℓ, tone ξ (1 * x * q) * step π u h f s i q
  simp only [inner_sum hz]
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne ℓ)), one_mul]
  refine Fintype.sum_equiv (address π u s i) _ _ (fun t => ?_)
  rw [step_at]

theorem zero_iff (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (S : Set (ZMod ℓ)ˣ) (h : ZMod ℓ) (f : VAt ℓ) :
    basis hz f ∈ sector ξ π (fun _ _ => 0) S h 0 ↔
      ∀ u ∈ S, ∀ s i t : ZMod ℓ, f s i (address π u s i t) =
        f t (i + u.inv * h) (address π u s (i + u.inv * h) t) := by
  rw [mem_sector]
  have unit (u : (ZMod ℓ)ˣ) : tone ξ (0 * u.inv) = 1 := by
    rw [zero_mul, tone, ZMod.val_zero, pow_zero]
  simp only [unit, one_mul, through]
  constructor
  · intro hf u hu s i t
    have eq : step π u h f = f :=
      (basis hz).injective (funext fun a => funext fun b => funext (hf u hu a b))
    exact (congrArg (fun w : VAt ℓ => w s i (address π u s i t)) eq.symm).trans
      (step_at π u h f s i t)
  · intro hf u hu s i x
    have eq : step π u h f = f := by
      funext a b q
      obtain ⟨t, rfl⟩ := (address π u a b).surjective q
      exact (step_at π u h f a b t).trans (hf u hu a b t).symm
    rw [eq]

end Butson.ShiftChart.Frequency
end
