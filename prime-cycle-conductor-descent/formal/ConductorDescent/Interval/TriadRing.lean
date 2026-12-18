module

public import ConductorDescent.Interval.TriadInject
public import Mathlib.Algebra.Ring.InjSurj

/-!
# The commutative ring in logarithmic coordinates

Transfer the ring laws through the injective interpretation.
Powering and inversion use only integer arithmetic.
-/

public section

namespace ConductorDescent.Interval.Triad

universe u v

open Finset

instance : SMul ℕ K := ⟨nsmulRec⟩
instance : SMul ℤ K := ⟨zsmulRec nsmulRec⟩
instance : NatCast K := ⟨Nat.unaryCast⟩
instance : IntCast K := ⟨fun n => n • (1 : K)⟩

instance : Pow K ℕ := ⟨fun x n =>
  if n = 0 then 1 else if x.val = 728 then 0 else power (x.val * n)⟩

theorem value_pow (x : K) (n : ℕ) : value (x ^ n) = value x ^ n := by
  change value (if n = 0 then 1 else if x.val = 728 then 0 else power (x.val * n)) = _
  split
  next e => rw [e, pow_zero, value_one]
  next e =>
    split
    next h => rw [eq_zero.mp h, value_zero, zero_pow e]
    next h => rw [value_power, at_power h, pow_mul]

theorem value_nsmul (n : ℕ) (x : K) : value (n • x) = n • value x := by
  induction n with
  | zero => rw [zero_smul]; exact value_zero
  | succ n ih =>
    change value (n • x + x) = _
    rw [value_add, ih, succ_nsmul]

theorem value_zsmul (n : ℤ) (x : K) : value (n • x) = n • value x := by
  cases n with
  | ofNat n =>
    change value (n • x) = (n : ℤ) • value x
    rw [value_nsmul, natCast_zsmul]
  | negSucc n =>
    change value (-((n+1) • x)) = _
    rw [value_neg, value_nsmul, negSucc_zsmul]

theorem value_nat (n : ℕ) : value n = n := by
  induction n with
  | zero => rw [Nat.cast_zero (R := R)]; exact value_zero
  | succ n ih =>
    change value ((n : K) + 1) = _
    rw [value_add, ih, value_one, Nat.cast_succ]

theorem value_int (n : ℤ) : value n = n := by
  change value (n • (1 : K)) = _
  rw [value_zsmul, value_one, zsmul_one]

noncomputable instance : CommRing K :=
  injective.commRing value value_zero value_one value_add value_mul value_neg
    (fun x y => (value_add x (-y)).trans (by rw [value_neg, sub_eq_add_neg]))
    value_nsmul value_zsmul value_pow value_nat value_int

instance : CharP K 3 := by
  let := nontrivial
  refine ⟨fun n => ?_⟩
  rw [← injective.eq_iff, value_nat, value_zero, ← map_natCast cast, ← map_zero cast,
    cast.injective.eq_iff, ZMod.natCast_eq_zero_iff]

theorem mul_inv {x : K} (nz : x ≠ 0) : x * x⁻¹ = 1 := by
  have ne := mt eq_zero.mp nz
  have inv : x⁻¹ = power (728 - x.val) := by
    change (if x.val = 728 then 0 else power (728 - x.val)) = _
    rw [ite_eq_right ne]
  apply injective
  rw [inv, value_mul, at_power ne, value_power, ← pow_add, Nat.add_sub_of_le x.bound,
    period, value_one]

end ConductorDescent.Interval.Triad
