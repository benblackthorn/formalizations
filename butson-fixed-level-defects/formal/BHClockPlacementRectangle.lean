module

public import BHClockPlacement
public import BHC5Rectangle
public import BHC5RationalRows
public import Mathlib.Data.Fintype.Prod

public section

/- The clock is attached on the physical axis, not on the two
   rectangle coordinates independently. First expand its signed
   factor at the same letter as the seed. -/
noncomputable section

namespace Butson.ClockPlacement
open Butson.PrimeClock Butson.FourierLetter
open Butson.SheetMeasure
open scoped ComplexConjugate

variable {I : Type} {q : ℕ} [NeZero q] {ξ : ℂ}

private theorem clock_pair (hz : IsPrimitiveRoot ξ q) (s : (ZMod q)ˣ)
    (a c d : ZMod q) :
    tone ξ (a*d) ^ s.val.val * conj (tone ξ (c*d) ^ s.val.val) =
      tone ξ (s.val*(a-c)*d) := by
  let line (x : ZMod q) : Word q 1 := fun _ => x
  have one (x : ZMod q) : wave ξ (line x) (line d) = tone ξ (x*d) := by
    change (∏ _k : Fin 1, tone ξ (x*d)) = _
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
  have e := PrimeClock.phase hz s (ZMod.natCast_zmod_val s.val)
    (line a) (line c) (line 0) (line d)
  have diff : line 0 - freq s (line a) (line c) = line (s.val*(a-c)) := by
    funext k
    change 0 - s.val*(c-a) = s.val*(a-c)
    ring
  have z : tone ξ (0 : ZMod q) = 1 := by simp [tone]
  simpa only [diff, one, zero_mul, z, mul_one] using e

theorem signed_clock (hz : IsPrimitiveRoot ξ q) (s : (ZMod q)ˣ)
    (a b c d : ZMod q) :
    tone ξ (a*d) ^ s.val.val * conj (tone ξ (c*d) ^ s.val.val) *
      (tone ξ (c*b) ^ s.val.val * conj (tone ξ (a*b) ^ s.val.val)) =
      tone ξ (s.val*(a-c)*(d-b)) := by
  rw [clock_pair hz s a c d, clock_pair hz s c a b, ← tone_add hz]
  apply congrArg (fun x : ZMod q => tone ξ x)
  ring

private theorem scale (J : Type) [Fintype J] (m : ℕ) [NeZero m] :
    (Fintype.card (J × ZMod m) : ℂ)⁻¹ =
      (Fintype.card J : ℂ)⁻¹ * (m : ℂ)⁻¹ := by
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  by_cases h : (Fintype.card J : ℂ) = 0
  · simp [h]
  have hq : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  apply mul_left_cancel₀ (mul_ne_zero h hq)
  rw [mul_inv_cancel₀ (mul_ne_zero h hq), mul_mul_mul_comm,
    mul_inv_cancel₀ h, mul_inv_cancel₀ hq, one_mul]

variable [Fintype I]

theorem outside_rectangle (hz : IsPrimitiveRoot ξ q) (s : (ZMod q)ˣ)
    (H : Matrix I I ℂ) (i j k l : I) (a b c d : ZMod q) :
    rectangle (Cyclo.twist (attachClock q ξ H) s) ((i,a),(j,b)) ((k,c),(l,d)) =
      rectangle (Cyclo.twist H s) (i,j) (k,l) *
        ((q : ℂ)⁻¹ * tone ξ (s.val*(a-c)*(d-b))) := by
  rw [← signed_clock hz s a b c d]
  simp only [rectangle, Cyclo.twist, attachClock, Matrix.of_apply, scale I q,
    mul_pow, map_mul]
  ring

end Butson.ClockPlacement
