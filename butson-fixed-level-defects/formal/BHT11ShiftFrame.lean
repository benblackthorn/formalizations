module

public import BHT11ShiftZero
public import BHC5FourierShift

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- Fourier synthesis on the second clock coordinate turns the
   rectangle letters into simultaneous translations of the first. -/
noncomputable section

namespace Butson.ShiftChart

variable {ℓ : ℕ} [Fact ℓ.Prime]
open Butson.FourierLetter Butson.SheetMeasure.Partial

variable {ξ : ℂ}

theorem clock_read (ξ : ℂ) (u : (ZMod ℓ)ˣ) (z : TileAt ℓ) :
    clock ξ u z = letter ξ u z := by
  funext a x
  change (ℓ : ℂ)⁻¹ * (∑ b : ZMod ℓ, ∑ y : ZMod ℓ,
    tone ξ (u.val*((a-b)*(y-x))) * z b y) = _
  simp only [letter, mul_assoc]


/-- Partial Fourier synthesis on a prime-field tile with analysis as its inverse. -/
def frame (hz : IsPrimitiveRoot ξ ℓ) : TileAt ℓ ≃ₗ[ℂ] (TileAt ℓ) where
  toFun := synth ξ
  invFun := analyze ξ
  left_inv := analyze_synth hz (Nat.cast_ne_zero.mpr (NeZero.ne ℓ))
  right_inv := synth_analyze hz (Nat.cast_ne_zero.mpr (NeZero.ne ℓ))
  map_add' z w := by
    funext a b
    simp only [synth, transform, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    funext a b
    simp only [synth, transform, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    exact mul_left_comm _ _ _

theorem translated (hz : IsPrimitiveRoot ξ ℓ) (u : (ZMod ℓ)ˣ) (w : TileAt ℓ) :
    clock ξ u (frame hz w) = frame hz (shift u.inv w) := by
  rw [clock_read]
  exact shifted hz (Nat.cast_ne_zero.mpr (NeZero.ne ℓ)) u w

/-- Functions transforming by the prescribed character under translations by `m/u`. -/
@[expose] def strand (ξ : ℂ) (S : Set (ZMod ℓ)ˣ) (τ m : ZMod ℓ) : Submodule ℂ ((ZMod ℓ) → ℂ) where
  carrier := {f | ∀ u ∈ S, ∀ a : ZMod ℓ, f (a+u.inv*m) = tone ξ (τ*u.inv) * f a}
  zero_mem' := by
    intro u _ a
    simp only [Pi.zero_apply, mul_zero]
  add_mem' := by
    intro f g hf hg u hu a
    simp only [Pi.add_apply, hf u hu a, hg u hu a, mul_add]
  smul_mem' := by
    intro c f hf u hu a
    simp only [Pi.smul_apply, smul_eq_mul, hf u hu a]
    exact mul_left_comm _ _ _

theorem frame_iff (hz : IsPrimitiveRoot ξ ℓ) (S : Set (ZMod ℓ)ˣ) (τ : ZMod ℓ) (w : TileAt ℓ) :
    frame hz w ∈ clockSector ξ S τ ↔ ∀ m : ZMod ℓ, (fun a => w a m) ∈ strand ξ S τ m := by
  rw [mem_clock]
  constructor
  · intro e m u hu a
    have h := e u hu
    rw [translated, ← map_smul] at h
    exact congrFun (congrFun ((frame hz).injective h) a) m
  · intro e u hu
    rw [translated, ← map_smul]
    apply congrArg (frame hz)
    funext a m
    exact e m u hu a

/-- Decompose a clock eigenspace into its independent translation frequencies. -/
def strandEquiv (hz : IsPrimitiveRoot ξ ℓ) (S : Set (ZMod ℓ)ˣ) (τ : ZMod ℓ) :
    (∀ m : ZMod ℓ, strand ξ S τ m) ≃ₗ[ℂ] clockSector ξ S τ where
  toFun f := ⟨frame hz (fun a m => (f m).val a),
    (frame_iff hz S τ _).mpr (fun m => (f m).property)⟩
  invFun z m := ⟨(fun a => (frame hz).symm z.val a m), by
    refine (frame_iff hz S τ ((frame hz).symm z.val)).mp ?_ m
    rw [(frame hz).apply_symm_apply]
    exact z.property⟩
  left_inv f := by
    funext m
    apply Subtype.ext
    funext a
    exact congrFun (congrFun ((frame hz).symm_apply_apply (fun b n => (f n).val b)) a) m
  right_inv z := Subtype.ext ((frame hz).apply_symm_apply z.val)
  map_add' f g := Subtype.ext (map_add (frame hz)
    (fun a m => (f m).val a) (fun a m => (g m).val a))
  map_smul' c f := Subtype.ext (map_smul (frame hz) c (fun a m => (f m).val a))

end Butson.ShiftChart
