module

public import BHT11ShiftFlow
public import BHC5PartialFourier

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/-! One x-transform, independent of u, on the ordered triples (s,i,q).
The frequency attached to the state is positive in synthesis. -/
noncomputable section
open Butson.SheetMeasure Butson.FourierLetter
namespace Butson.ShiftChart.Frequency

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable {ξ : ℂ}

/-- Change the final coordinate of each frequency slice by partial Fourier synthesis. -/
@[expose] def basis (hz : IsPrimitiveRoot ξ ℓ) : VAt ℓ ≃ₗ[ℂ] (VAt ℓ) where
  toFun f s := Partial.synth ξ (f s)
  invFun z s := Partial.analyze ξ (z s)
  left_inv f :=
    funext (fun s => Partial.analyze_synth hz (Nat.cast_ne_zero.mpr (NeZero.ne ℓ)) (f s))
  right_inv z :=
    funext (fun s => Partial.synth_analyze hz (Nat.cast_ne_zero.mpr (NeZero.ne ℓ)) (z s))
  map_add' f g := by
    funext s i x
    simp only [Partial.synth, Partial.transform, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
  map_smul' c f := by
    funext s i x
    change (∑ q : ZMod ℓ, tone ξ (1 * x * q) * (c * f s i q)) =
      c * ∑ q : ZMod ℓ, tone ξ (1 * x * q) * f s i q
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Label a candidate site by its twisted displacement in the permuted block. -/
@[expose] def address (π : ZMod ℓ → Equiv.Perm (ZMod ℓ)) (u :
    (ZMod ℓ)ˣ) (s i : ZMod ℓ) : Equiv.Perm (ZMod ℓ) where
  toFun t := u.val * (π i t - π i s)
  invFun q := (π i).symm (u.inv * q + π i s)
  left_inv t := by
    dsimp only
    rw [← mul_assoc, u.inv_val, one_mul, sub_add_cancel, Equiv.symm_apply_apply]
  right_inv q := by
    dsimp only
    rw [Equiv.apply_symm_apply, add_sub_cancel_right, ← mul_assoc, u.val_inv, one_mul]

/-- Transport a frequency coefficient by reconstructing its site and changing its block. -/
def step (π : ZMod ℓ → Equiv.Perm (ZMod ℓ)) (u : (ZMod ℓ)ˣ) (h : ZMod ℓ) (f : VAt ℓ) : VAt ℓ :=
  fun s i q =>
    let t := (address π u s i).symm q
    let j := i + u.inv * h
    f t j (address π u s j t)

theorem step_at (π : ZMod ℓ → Equiv.Perm (ZMod ℓ)) (u : (ZMod ℓ)ˣ)
    (h : ZMod ℓ) (f : VAt ℓ) (s i t : ZMod ℓ) :
    step π u h f s i (address π u s i t) =
      f t (i + u.inv * h) (address π u s (i + u.inv * h) t) := by
  simp only [step, Equiv.symm_apply_apply]

end Butson.ShiftChart.Frequency
end
