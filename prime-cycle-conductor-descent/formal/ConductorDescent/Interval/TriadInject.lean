module

public import ConductorDescent.Interval.TriadEvaluate

/-!
# Addition and uniqueness of the logarithm

No positive exponent below 728 is a period, since such
a period would give a second zero in the Zech test.
-/

public section

namespace ConductorDescent.Interval.Triad

universe u v

open Finset

theorem reduce (n : ℕ) : g ^ (n % 728) = g ^ n := by
  rw [← value_power, ← value_power]
  congr 1
  simp only [power, Nat.mod_mod]

private theorem nonzero (n : ℕ) : g ^ n ≠ 0 := by
  let := nontrivial
  intro z
  have h : g ^ n * g ^ (728 - n % 728) = 1 := by
    rw [← reduce n, ← pow_add, Nat.add_sub_of_le (Nat.mod_lt _ (by decide)).le, period]
  rw [z, zero_mul] at h
  exact zero_ne_one h

private theorem period_unique {n : ℕ} (lt : n < 728) (eq : g^n = 1) : n = 0 := by
  let i : Fin 728 := ⟨(364+n)%728, Nat.mod_lt _ (by decide)⟩
  have same : g^i.val = g^364 := by
    change g ^ ((364+n) % 728) = _
    rw [reduce, pow_add, eq, mul_one]
  have z : g ^ 364 + 1 = 0 := by
    have e := value_zech 364
    rw [ite_eq_left (by decide +kernel)] at e
    exact e.symm
  have eq := value_zech i
  rw [same, z] at eq
  have atZero : zech i.val = 728 := by
    by_contra ne
    rw [ite_eq_right ne] at eq
    exact nonzero _ eq
  have h := (zech_check i).2.2.mp atZero
  change (364+n)%728 = 364 at h
  omega

private theorem unique {n m : ℕ} (lt : m < 728) (le : n ≤ m) (eq : g^n = g^m) : n = m := by
  have z : g ^ (m-n) = 1 := by
    have a := congrArg (· * g ^ (728-n)) eq
    change g ^ n * _ = g ^ m * _ at a
    rw [← pow_add, ← pow_add, show n + (728-n) = 728 by omega,
      show m + (728-n) = (m-n) + 728 by omega, pow_add, period, mul_one] at a
    exact a.symm
  have := period_unique (by omega) z
  omega

theorem injective : Function.Injective value := by
  intro x y eq
  by_cases l : x.val = 728
  · rw [eq_zero.mp l, value_zero] at eq
    by_cases r : y.val = 728
    · rw [eq_zero.mp l, eq_zero.mp r]
    rw [at_power r] at eq
    exact (nonzero _ eq.symm).elim
  by_cases r : y.val = 728
  · rw [at_power l, eq_zero.mp r, value_zero] at eq
    exact (nonzero _ eq).elim
  rw [at_power l, at_power r] at eq
  have same : x.val = y.val := by
    rcases le_total x.val y.val with h | h
    · exact unique (lt_of_le_of_ne y.bound r) h eq
    exact (unique (lt_of_le_of_ne x.bound l) h eq.symm).symm
  cases x
  cases y
  rw [K.mk.injEq]
  exact same

theorem value_add (x y : K) : value (x + y) = value x + value y := by
  change value (if x.val = 728 then y else if y.val = 728 then x else
    let u := zech ((y.val + 728 - x.val) % 728)
    if u = 728 then 0 else power (x.val + u)) = _
  by_cases l : x.val = 728
  · rw [ite_eq_left l, eq_zero.mp l, value_zero, zero_add]
  by_cases r : y.val = 728
  · rw [ite_eq_right l, ite_eq_left r, eq_zero.mp r, value_zero, add_zero]
  rw [ite_eq_right l, ite_eq_right r, at_power l, at_power r]
  let i : Fin 728 := ⟨(y.val + 728 - x.val) % 728, Nat.mod_lt _ (by decide)⟩
  have prod : g^x.val * g^i.val = g^y.val := by
    change _ * g ^ ((y.val + 728 - x.val) % 728) = _
    rw [reduce, ← pow_add, Nat.add_sub_of_le (x.bound.trans (Nat.le_add_left _ _)),
      pow_add, period, mul_one]
  change value (if zech i.val = 728 then 0 else power (x.val + zech i.val)) = _
  rw [show g^x.val + g^y.val = g^x.val * (g^i.val+1) by rw [mul_add, mul_one, prod, add_comm]]
  have add := value_zech i
  split
  next h =>
    rw [ite_eq_left h] at add
    rw [value_zero, ← add, mul_zero]
  next h =>
    rw [ite_eq_right h] at add
    rw [value_power, pow_add, add]

end ConductorDescent.Interval.Triad
