module

public import RFT31RigidFourier
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

public section

namespace RF.Central11.CoefficientSaturation

open scoped BigOperators

/-- Character value at a frequency and position modulo eleven. -/
@[expose] noncomputable def character (q : ℂ) (k j : ZMod 11) : ℂ :=
  (q ^ k.val) ^ j.val

/-- Character sum with the given coefficients. -/
@[expose] noncomputable def read (q : ℂ) (a : ZMod 11 → ℤ) (k : ZMod 11) : ℂ :=
  ∑ j, character q k j * (a j : ℂ)

theorem periodic {x : ℂ} (h : x ^ 11 = 1) (a : ℕ) :
    x ^ (a % 11) = x ^ a := by
  have e := congrArg (fun m : ℕ => x ^ m) (Nat.mod_add_div a 11)
  simpa only [pow_add, pow_mul, h, one_pow, mul_one] using e

open Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace
  renaming exchange → power_flip

theorem character_add {q : ℂ} (hq : IsPrimitiveRoot q 11) (k i j : ZMod 11) :
    character q k (i + j) = character q k i * character q k j := by
  have hp : (q ^ k.val) ^ 11 = 1 := by rw [power_flip, hq.pow_eq_one, one_pow]
  unfold character
  rw [ZMod.val_add, periodic hp, pow_add]

private theorem unit_conj {q : ℂ} (hq : IsPrimitiveRoot q 11) :
    q * (starRingEnd ℂ) q = 1 := by
  rw [mul_comm, Complex.conj_mul', hq.norm'_eq_one (by decide)]
  simp

export Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace (unit_conj_power)

theorem character_pair {q : ℂ} (hq : IsPrimitiveRoot q 11) (k i j : ZMod 11) :
    character q k i * (starRingEnd ℂ) (character q k j) =
      character q k (i-j) := by
  have hc : character q k j * (starRingEnd ℂ) (character q k j) = 1 :=
    unit_conj_power (unit_conj_power (unit_conj hq) k.val) j.val
  have he : character q k i = character q k (i-j) * character q k j := by
    rw [← character_add hq, sub_add_cancel]
  rw [he, mul_assoc, hc, mul_one]

theorem read_zero (q : ℂ) (a : ZMod 11 → ℤ) :
    read q a 0 = ((∑ i : ZMod 11, a i : ℤ) : ℂ) := by
  simp [read, character, Int.cast_sum]

end RF.Central11.CoefficientSaturation
