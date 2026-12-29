module

public import Cyc22SquareCarrierWaveGeometry
public import Cyc22EraseFourCharacterLift
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi
open Cyc22.Rect.Grading.Regular.Singleton (factorBit)

export Legendre.Kary.Signed.C22PrimeNewton (F)
/-- Complex function on the layer field. -/
abbrev Line := F → ℂ

/-- Twelfth-power wave at the natural representative of a residue. -/
@[expose] def val (q : ℂ) (t : F) : ℂ := q ^ (12 * t.val)
/-- Layer wave with the indicated nonzero slope. -/
@[expose] def wave (q : ℂ) (w : MapKey) (t : F) : ℂ := val q (step w * t)
/-- Parity sign negative only when both bits are true. -/
@[expose] def sign := @Cyc22.Rect.Grading.Regular.Singleton.factorBit
open Cyc22.LengthInterface renaming coeff → raw

variable {q : ℂ}

theorem reduce (hq : IsPrimitiveRoot q 22) (k : ℕ) : q ^ k = q ^ (k % 22) := by
  calc
    _ = q ^ (k % 22 + 22 * (k / 22)) := congrArg (q ^ ·) (Nat.mod_add_div k 22).symm
    _ = _ := by rw [pow_add, pow_mul, hq.pow_eq_one, one_pow, mul_one]

export Cyc22.Shared93 (half)

theorem val_zero (q : ℂ) : val q 0 = 1 := by simp [val]

theorem val_add (hq : IsPrimitiveRoot q 22) (x y : F) :
    val q (x + y) = val q x * val q y := by
  have eq : ∀ a b : F, (12 * (a + b).val) % 22 = (12 * a.val + 12 * b.val) % 22 := by
    decide
  unfold val
  rw [← pow_add, reduce hq, eq, ← reduce hq]

theorem val_cancel (hq : IsPrimitiveRoot q 22) (x : F) :
    val q (-x) * val q x = 1 := by rw [← val_add hq, neg_add_cancel, val_zero]

theorem wave_zero (q : ℂ) (w : MapKey) : wave q w 0 = 1 := by
  rw [wave, mul_zero, val_zero]

theorem wave_add (hq : IsPrimitiveRoot q 22) (w : MapKey) (x y : F) :
    wave q w (x+y) = wave q w x * wave q w y := by
  unfold wave
  rw [mul_add, val_add hq]

theorem wave_ne (hq : IsPrimitiveRoot q 22) (w : MapKey) {x : F} (hx : x ≠ 0) :
    wave q w x ≠ 1 := by
  have pos : ∀ (d : Fin 10) (y : F), y ≠ 0 → (12 * (fld d.succ * y).val) % 22 ≠ 0 := by
    decide
  rw [wave, val, reduce hq]
  exact hq.pow_ne_one_of_pos_of_lt (pos w.2 x hx) (Nat.mod_lt _ (by decide))

theorem raw_tag (hq : IsPrimitiveRoot q 22) (a b : Bool) (x y : F) :
    raw q (Split.tag a x) (Split.tag b y) = sign a b * val q (x*y) := by
  have e : ∀ (r k : Bool) (s t : F),
      ((Split.tag r s).val * (Split.tag k t).val) % 22 =
      ((if r && k then 11 else 0) + 12 * (s*t).val) % 22 := by decide
  unfold raw
  rw [reduce hq, e, ← reduce hq, pow_add]
  cases a <;> cases b <;> simp [sign,factorBit, val, half hq]

theorem raw_aff (hq : IsPrimitiveRoot q 22) (w : MapKey) (a b : Bool) (x y : F) :
    raw q (Split.tag a (aff w x)) (Split.tag b y) =
      sign a b * (val q (fld w.1 * y) * wave q w (x*y)) := by
  erw [raw_tag hq]
  change sign a b * val q ((fld w.1 + step w * x) * y) = _
  rw [add_mul, mul_assoc (step w), val_add hq]; rfl

/-- Translation by one as a permutation with inverse translation by minus one. -/
@[expose] def addOneEquiv : F ≃ F where
  toFun x := x+1
  invFun x := x-1
  left_inv _ := by simp
  right_inv _ := by simp

theorem orth (hq : IsPrimitiveRoot q 22) (w : MapKey) (x : F) :
    (∑ t : F, wave q w (t*x)) = if x = 0 then 11 else 0 := by
  by_cases hx : x = 0
  · subst x
    have n : Fintype.card F = 11 := by decide
    simp [wave_zero, n]
  · rw [ite_eq_right hx]
    have e : (∑ t : F, wave q w (t*x)) = (∑ t : F, wave q w (t*x)) * wave q w x := by
      calc
        _ = ∑ t : F, wave q w ((t+1)*x) :=
          (Equiv.sum_comp addOneEquiv (fun t => wave q w (t*x))).symm
        _ = _ := by simp only [add_mul, one_mul, wave_add hq, Finset.sum_mul]
    by_contra bad
    exact wave_ne hq w hx (mul_left_cancel₀ bad (e.symm.trans (mul_one _).symm))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
end
