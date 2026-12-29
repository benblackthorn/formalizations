module

public import BHT11ShiftFrame

import Mathlib.Algebra.Field.ZMod

public section

/- At a nonzero Fourier index m the first letter determines all
   values. The inverse must still satisfy each of the other letters. -/
noncomputable section

namespace Butson.ShiftChart

variable {ℓ : ℕ} [Fact ℓ.Prime]
open Butson.FourierLetter

variable {ξ : ℂ}

theorem start (hz : IsPrimitiveRoot ξ ℓ) (S : Set (ZMod ℓ)ˣ) (hS : 1 ∈ S)
    (τ m : ZMod ℓ) (f : strand ξ S τ m) (a : ZMod ℓ) :
    f.val (a*m) = tone ξ (τ*a) * f.val 0 := by
  have e : ∀ u ∈ S, ∀ b : ZMod ℓ,
      f.val (b+u.inv*m) = tone ξ (τ*u.inv) * f.val b := f.property
  have step (b : ZMod ℓ) : f.val (b+m) = tone ξ τ * f.val b := by
    have g := e 1 hS b
    change f.val (b+1*m) = tone ξ (τ*1) * f.val b at g
    simpa only [one_mul, mul_one] using g
  have walk (n : ℕ) : f.val ((n : ZMod ℓ)*m) = tone ξ (τ*(n : ZMod ℓ)) * f.val 0 := by
    induction n with
    | zero => simp [tone]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, step, ih, mul_add, mul_one, tone_add hz]
      rw [mul_left_comm, ← mul_assoc]
  have g := walk a.val
  rw [ZMod.natCast_zmod_val] at g
  exact g

/-- A nonzero translation frequency has one free value, read at zero. -/
def moving (hz : IsPrimitiveRoot ξ ℓ) (S : Set (ZMod ℓ)ˣ) (hS : 1 ∈ S)
    (τ m : ZMod ℓ) (hm : m ≠ 0) :
    strand ξ S τ m ≃ₗ[ℂ] (Unit → ℂ) where
  toFun f _ := f.val 0
  invFun c := ⟨fun a => tone ξ (τ*(a/m)) * c (), by
    intro u _ a
    have cancel : (u.inv*m)/m = u.inv := by
      apply mul_right_cancel₀ hm
      exact div_mul_cancel₀ _ hm
    change tone ξ (τ*((a+u.inv*m)/m)) * c () =
      tone ξ (τ*u.inv) * (tone ξ (τ*(a/m)) * c ())
    rw [add_div, cancel, mul_add, tone_add hz, mul_assoc, mul_left_comm]⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    have e := start hz S hS τ m f (a/m)
    rw [div_mul_cancel₀ _ hm] at e
    exact e.symm
  right_inv c := by
    funext i
    cases i
    change tone ξ (τ*(0/m)) * c () = c ()
    simp [tone]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- At zero frequency and trivial eigenphase every function on the ℓ sites is allowed. -/
def idle (ξ : ℂ) (S : Set (ZMod ℓ)ˣ) :
    strand ξ S 0 0 ≃ₗ[ℂ] ((ZMod ℓ) → ℂ) where
  toFun f := f.val
  invFun c := ⟨c, by
    intro u _ a
    rw [mul_zero, zero_mul, add_zero]
    simp [tone]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem quiet (hz : IsPrimitiveRoot ξ ℓ) (S : Set (ZMod ℓ)ˣ) (hS : 1 ∈ S)
    (τ : ZMod ℓ) (ht : τ ≠ 0) (f : strand ξ S τ 0) : f.val = 0 := by
  have e : ∀ u ∈ S, ∀ b : ZMod ℓ,
      f.val (b+u.inv*0) = tone ξ (τ*u.inv) * f.val b := f.property
  funext a
  change f.val a = 0
  have g := e 1 hS a
  change f.val (a+1*0) = tone ξ (τ*1) * f.val a at g
  rw [mul_zero, add_zero, mul_one] at g
  by_contra h
  have r : tone ξ τ = 1 := mul_right_cancel₀ h (g.symm.trans (one_mul _).symm)
  have dvd := (hz.pow_eq_one_iff_dvd τ.val).mp r
  exact ht ((ZMod.natCast_zmod_val τ).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr dvd))

/-- A nontrivial eigenphase at zero frequency leaves only the zero function. -/
def vacant (hz : IsPrimitiveRoot ξ ℓ) (S : Set (ZMod ℓ)ˣ) (hS : 1 ∈ S)
    (τ : ZMod ℓ) (ht : τ ≠ 0) : strand ξ S τ 0 ≃ₗ[ℂ] (Empty → ℂ) where
  toFun _ := 0
  invFun _ := 0
  left_inv f := Subtype.ext (quiet hz S hS τ ht f).symm
  right_inv _ := by funext i; cases i
  map_add' _ _ := by funext i; cases i
  map_smul' _ _ := by funext i; cases i

end Butson.ShiftChart
