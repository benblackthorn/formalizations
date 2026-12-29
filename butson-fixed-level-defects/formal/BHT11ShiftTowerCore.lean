module

public import BHT11ShiftFlow
public import BHC5FourierLetter

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace Butson.ShiftChart.Tower

variable {ℓ : ℕ} [Fact ℓ.Prime]
open Butson.FourierLetter

variable {ξ : ℂ}

/-- Contribution of the order-ℓ² block seed to the twisted rectangle phase. -/
@[expose] def seedPhase (ξ : ℂ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ))
    (u : (ZMod ℓ)ˣ) (i j m n : AxisAt ℓ) : ℂ :=
  tone ξ (u.val * ((i.2-m.2)*(n.1-j.1) + skew π D i.1 m.1 j.1 n.1 j.2 n.2))

private theorem core_cut (u : (ZMod ℓ)ˣ) (h k l : ZMod ℓ) :
    h - u.val*(l-k) = 0 ↔ l = k + u.inv*h := by
  rw [sub_eq_zero]
  constructor
  · intro e
    rw [e, ← mul_assoc, u.inv_val, one_mul, add_comm k, sub_add_cancel]
  · intro e
    rw [e, add_sub_cancel_left, ← mul_assoc, u.val_inv, one_mul]

private theorem core_inner (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (u : (ZMod ℓ)ˣ) (h : ZMod ℓ)
    (z : VAt ℓ) (s a k x t l y : ZMod ℓ) :
    (∑ b : ZMod ℓ, seedPhase ξ π D u (s,a) (k,x) (t,b) (l,y) *
        (tone ξ (h*b) * z t l y)) =
    if l = k + u.inv*h then (ℓ:ℂ) * (tone ξ (h*a) *
      (tone ξ (u.val * skew π D s t k l x y) * z t l y)) else 0 := by
  calc
    _ = (if h-u.val*(l-k) = 0 then (ℓ:ℂ) else 0) *
        (tone ξ (u.val * (a*(l-k) + skew π D s t k l x y)) * z t l y) := by
      have hs : (∑ b : ZMod ℓ, tone ξ ((h-u.val*(l-k))*b)) =
          if h-u.val*(l-k) = 0 then (ℓ:ℂ) else 0 := by
        simpa using tone_sum hz (h-u.val*(l-k))
      rw [← hs, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro b _
      unfold seedPhase
      rw [← mul_assoc, ← mul_assoc, ← tone_add hz, ← tone_add hz]
      apply congrArg (· * z t l y)
      apply congrArg (tone ξ)
      ring
    _ = _ := by
      simp only [core_cut u h k l]
      by_cases e : l = k + u.inv*h
      · rw [ite_eq_left e, ite_eq_left e, ← mul_assoc (tone ξ (h*a)), ← tone_add hz]
        apply congrArg ((ℓ:ℂ) * ·)
        apply congrArg (· * z t l y)
        apply congrArg (tone ξ)
        rw [sub_eq_zero.mp ((core_cut u h k l).mpr e)]
        ring
      · rw [ite_eq_right e, ite_eq_right e, zero_mul]

/-- The surviving seed-column slot is k+u⁻¹h, not k−u⁻¹h. -/
theorem core_sum (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (u : (ZMod ℓ)ˣ) (h : ZMod ℓ) (z : VAt ℓ) (i j : AxisAt ℓ) :
    (∑ m : AxisAt ℓ, ∑ n : AxisAt ℓ, seedPhase ξ π D u i j m n *
        (tone ξ (h*m.2) * z m.1 n.1 n.2)) =
      (ℓ:ℂ)^2 * (tone ξ (h*i.2) * flow ξ π D u h z i.1 j.1 j.2) := by
  obtain ⟨s,a⟩ := i
  obtain ⟨k,x⟩ := j
  have cut (t : ZMod ℓ) :
      (∑ b : ZMod ℓ, ∑ l : ZMod ℓ, ∑ y : ZMod ℓ, seedPhase ξ π D u (s,a) (k,x) (t,b) (l,y) *
        (tone ξ (h*b) * z t l y)) =
      ∑ y : ZMod ℓ, (ℓ:ℂ) * (tone ξ (h*a) *
        (tone ξ (u.val * skew π D s t k (k + u.inv*h) x y) * z t (k + u.inv*h) y)) := by
    rw [Finset.sum_comm]
    have cut' (l : ZMod ℓ) :
        (∑ b : ZMod ℓ, ∑ y : ZMod ℓ, seedPhase ξ π D u (s,a) (k,x) (t,b) (l,y) *
          (tone ξ (h*b) * z t l y)) =
        if l = k + u.inv*h then ∑ y : ZMod ℓ, (ℓ:ℂ) * (tone ξ (h*a) *
          (tone ξ (u.val * skew π D s t k l x y) * z t l y)) else 0 := by
      rw [Finset.sum_comm]
      by_cases e : l = k + u.inv*h
      · simp only [core_inner hz, ite_eq_left e]
      · simp only [core_inner hz, ite_eq_right e, Finset.sum_const_zero]
    simp only [cut', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Fintype.sum_prod_type, cut]
  change _ = (ℓ:ℂ)^2 * (tone ξ (h*a) * ((ℓ:ℂ)⁻¹ * ∑ t : ZMod ℓ, ∑ y : ZMod ℓ,
    tone ξ (u.val * skew π D s t k (k + u.inv*h) x y) * z t (k + u.inv*h) y))
  simp only [← Finset.mul_sum]
  have hn : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  have alg (x y : ℂ) : (ℓ : ℂ)^2 * (x * ((ℓ : ℂ)⁻¹ * y)) = ℓ * (x * y) := by
    rw [sq, mul_assoc, mul_left_comm x, ← mul_assoc (ℓ : ℂ) _ (x * y), mul_inv_cancel₀ hn, one_mul]
  rw [alg]

end Butson.ShiftChart.Tower
end
