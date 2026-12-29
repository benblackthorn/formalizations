module

public import BHP8ClockFields
public import BHP3LevelCross

public section

/- The q-clock itself supplies a primitive corner: keep both
   words of six-valued indices fixed, and vary the last coordinates only. -/
noncomputable section

namespace Butson.EightMoment
open Butson.ClockPlacement (attachClock)
open Butson.FourierLetter (tone)
open BHP3Rect.Level (attainable)

variable {q : ℕ} [NeZero q]

/-- Companion of the origin with Fourier coordinate one. -/
def nextClock (q r : ℕ) : Extended q r := ((fun _ => 0),1)

theorem clock_cross (h : 8 ∣ q) (r : ℕ) :
    let H := clock q r
    let o := origin q r
    let p := nextClock q r
    H p p * H o o = root q * (H p o * H o p) := by
  have greater : 1 < q :=
    Nat.lt_of_lt_of_le (by decide : 1 < 8) (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) h)
  have at_one : (1 : ZMod q).val = 1 := by
    have a : ((1 : ℕ) : ZMod q).val = 1 := by
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt greater]
    simpa only [Nat.cast_one] using a
  have z : tone (root q) (0 : ZMod q) = 1 := by simp [tone]
  have t : tone (root q) (1 : ZMod q) = root q := by
    change root q ^ (1 : ZMod q).val = _
    rw [at_one,pow_one]
  simp only [clock,origin,nextClock,attachClock,Matrix.of_apply,mul_zero,mul_one,z,t]
  ring

/-- Independently rephase rows and columns of the tensor power with one Fourier factor. -/
def phaseClock (q r : ℕ) (a b : Extended q r → ℂ) (x y : Extended q r) :=
  a x * clock q r x y * b y

theorem phase_cross (h : 8 ∣ q) (r : ℕ) (a b : Extended q r → ℂ) :
    let Y := phaseClock q r a b
    let p := nextClock q r
    let o := origin q r
    Y p p * Y o o = root q * (Y p o * Y o p) := by
  let X := clock q r
  let o := origin q r
  let p := nextClock q r
  let Y := phaseClock q r a b
  have base : X p p * X o o = root q * (X p o * X o p) := clock_cross h r
  change Y p p * Y o o = root q * (Y p o * Y o p)
  calc
    _ = (a p * a o * b p * b o) * (X p p * X o o) := by
      dsimp only [Y,phaseClock,X]
      ring
    _ = _ := by
      rw [base]
      dsimp only [Y,phaseClock,X]
      ring

theorem clock_least (h : 8 ∣ q) (r : ℕ) :
    IsLeast (attainable (clock q r)) q := by
  constructor
  · refine ⟨Nat.pos_of_ne_zero (NeZero.ne q), fun _ => 1, fun _ => 1, ?_, ?_, ?_⟩
    · intro i
      rw [map_one,one_mul]
    · intro j
      rw [map_one,one_mul]
    · intro i j
      rw [one_mul,mul_one,clock_level h]
  · rintro k ⟨hk,a,b,_,_,e⟩
    let o := origin q r
    let p := nextClock q r
    let Y := phaseClock q r a b
    have rel : Y p p * Y o o = root q * (Y p o * Y o p) := phase_cross h r a b
    have ey (x y : Extended q r) : Y x y ^ k = 1 := e x y
    have t := congrArg (fun z : ℂ => z ^ k) rel
    change (Y p p * Y o o)^k = (root q * (Y p o * Y o p))^k at t
    rw [mul_pow (Y p p),mul_pow (root q),mul_pow (Y p o),
      ey p p,ey o o,ey p o,ey o p] at t
    simp only [mul_one] at t
    exact Nat.le_of_dvd hk ((primitive q).dvd_of_pow_eq_one k t.symm)

end Butson.EightMoment
