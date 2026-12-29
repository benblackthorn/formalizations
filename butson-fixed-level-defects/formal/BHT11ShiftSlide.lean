module

public import BHT11ShiftFlow

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- At a fixed nonzero h the same multiplier works for every letter.
   Its exponent contains k, not the translated input l. -/
noncomputable section

namespace Butson.ShiftChart

variable {ℓ : ℕ} [Fact ℓ.Prime]
open Butson.FourierLetter

variable {ξ : ℂ} {h : ZMod ℓ}

/-- Multiply a slice by the block character that shifts the target eigenphase by `τ`. -/
def slide (ξ : ℂ) (h τ : ZMod ℓ) (z : VAt ℓ) : VAt ℓ :=
  fun s k x => tone ξ (τ*(k/h)) * z s k x

theorem slide_flow (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (u : (ZMod ℓ)ˣ) (hh : h ≠ 0)
    (τ : ZMod ℓ) (z : VAt ℓ) (s k x : ZMod ℓ) :
    flow ξ π D u h (slide ξ h τ z) s k x =
      tone ξ (τ*u.inv) * slide ξ h τ (flow ξ π D u h z) s k x := by
  have cancel : (u.inv*h)/h = u.inv := by
    apply mul_right_cancel₀ hh
    exact div_mul_cancel₀ _ hh
  have phase : tone ξ (τ*((k+u.inv*h)/h)) =
      tone ξ (τ*u.inv) * tone ξ (τ*(k/h)) := by
    rw [add_div, cancel, mul_add, tone_add hz, mul_comm]
  change (ℓ : ℂ)⁻¹ * (∑ t : ZMod ℓ, ∑ y : ZMod ℓ,
      tone ξ (u.val * skew π D s t k (k + u.inv*h) x y) *
      (tone ξ (τ*((k+u.inv*h)/h)) * z t (k+u.inv*h) y)) =
    tone ξ (τ*u.inv) * (tone ξ (τ*(k/h)) * ((ℓ : ℂ)⁻¹ * ∑ t : ZMod ℓ, ∑ y : ZMod ℓ,
      tone ξ (u.val * skew π D s t k (k + u.inv*h) x y) * z t (k+u.inv*h) y))
  simp only [phase, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem slide_mem (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (S : Set (ZMod ℓ)ˣ) (hh : h ≠ 0) (τ b : ZMod ℓ) {z : VAt ℓ}
    (e : z ∈ sector ξ π D S h b) :
    slide ξ h τ z ∈ sector ξ π D S h (τ+b) := by
  rw [mem_sector] at e ⊢
  intro u hu s k x
  rw [slide_flow hz π D u hh, add_mul, tone_add hz]
  unfold slide
  rw [e u hu s k x]
  ring

private theorem off (hz : IsPrimitiveRoot ξ ℓ) (h τ : ZMod ℓ) (z : VAt ℓ) :
    slide ξ h (-τ) (slide ξ h τ z) = z := by
  funext s k x
  change tone ξ ((-τ)*(k/h)) * (tone ξ (τ*(k/h)) * z s k x) = _
  rw [← mul_assoc, ← tone_add hz, neg_mul, neg_add_cancel]
  simp [tone]

/-- At nonzero frequency, identify the neutral and prescribed eigenphase sectors. -/
def shiftEquiv (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (S : Set (ZMod ℓ)ˣ) {h : ZMod ℓ} (hh : h ≠ 0) (τ : ZMod ℓ) :
    sector ξ π D S h 0 ≃ₗ[ℂ] sector ξ π D S h τ where
  toFun z := ⟨slide ξ h τ z.val, by
    simpa only [add_zero] using slide_mem hz π D S hh τ 0 z.property⟩
  invFun z := ⟨slide ξ h (-τ) z.val, by
    simpa only [neg_add_cancel] using slide_mem hz π D S hh (-τ) τ z.property⟩
  left_inv z := Subtype.ext (off hz h τ z.val)
  right_inv z := Subtype.ext (by
    simpa only [neg_neg] using off hz h (-τ) z.val)
  map_add' z w := by
    apply Subtype.ext
    funext s k x
    exact mul_add (tone ξ (τ*(k/h))) (z.val s k x) (w.val s k x)
  map_smul' c z := by
    apply Subtype.ext
    funext s k x
    exact mul_left_comm (tone ξ (τ*(k/h))) c (z.val s k x)

end Butson.ShiftChart
