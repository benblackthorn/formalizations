module

public import BHT11ShiftSeed

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- The row mode is +h*a.  The external frequency enters the seed
   equation with its own signed value τ.  No physical array chosen. -/
noncomputable section

namespace Butson.ShiftChart

variable {ℓ : ℕ} [Fact ℓ.Prime]
open Butson.FourierLetter

/-- Complex functions of the three prime-field coordinates remaining after a frequency is fixed. -/
abbrev VAt (ℓ : ℕ) := (ZMod ℓ) → (ZMod ℓ) → (ZMod ℓ) → ℂ

/-- Alternating block exponent from the permutations and the additive offsets. -/
@[expose] def skew (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (s t k l x y : ZMod ℓ) : ZMod ℓ :=
  (π l s - π l t)*y - (π k s - π k t)*x +
    D s l - D t l - D s k + D t k

/-- Twisted operator on one frequency slice, translating the block label by `h/u`. -/
@[expose] def flow (ξ : ℂ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ)) (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ))
    (u : (ZMod ℓ)ˣ) (h : ZMod ℓ) : VAt ℓ →ₗ[ℂ] (VAt ℓ) where
  toFun z s k x := (ℓ : ℂ)⁻¹ * ∑ t : ZMod ℓ, ∑ y : ZMod ℓ,
    tone ξ (u.val * skew π D s t k (k + u.inv*h) x y) * z t (k + u.inv*h) y
  map_add' z w := by
    funext s k x
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    funext s k x
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro y _
    ring

/-- Common eigenspace with eigenphase of exponent `τ/u` for each selected unit. -/
@[expose] def common {M : Type} [AddCommGroup M] [Module ℂ M]
    (ξ : ℂ) (S : Set (ZMod ℓ)ˣ) (τ : ZMod ℓ) (L : (ZMod ℓ)ˣ → M →ₗ[ℂ] M) : Submodule ℂ M where
  carrier := {z | ∀ u ∈ S, L u z = tone ξ (τ*u.inv) • z}
  zero_mem' := by
    intro u _
    rw [map_zero, smul_zero]
  add_mem' := by
    intro z w hz hw u hu
    rw [map_add, hz u hu, hw u hu, smul_add]
  smul_mem' := by
    intro c z hz u hu
    rw [map_smul, hz u hu, smul_comm]

/-- Common eigenphase sector of the block operators at frequency `h`. -/
def sector (ξ : ℂ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ)) (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ))
    (S : Set (ZMod ℓ)ˣ) (h τ : ZMod ℓ) : Submodule ℂ (VAt ℓ) :=
  common ξ S τ (fun u => flow ξ π D u h)

theorem mem_sector (ξ : ℂ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ)) (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ))
    (S : Set (ZMod ℓ)ˣ) (h τ : ZMod ℓ) (z : VAt ℓ) :
    z ∈ sector ξ π D S h τ ↔
    ∀ u ∈ S, ∀ s k x, flow ξ π D u h z s k x = tone ξ (τ*u.inv) * z s k x := by
  change (∀ u ∈ S, flow ξ π D u h z = tone ξ (τ*u.inv) • z) ↔ _
  constructor
  · intro e u hu s k x
    exact congrFun (congrFun (congrFun (e u hu) s) k) x
  · intro e u hu
    funext s k x
    exact e u hu s k x

end Butson.ShiftChart
