module

public import ConductorDescent.Interval.TriadCode
public import ConductorDescent.Interval.TriadRoot

/-!
# Interpretation of logarithm arithmetic

The checked recurrence shows that the chosen element
has period dividing 728. Its 364th power is minus one.
The other entries in the logarithm table justify addition.
-/

public section

namespace ConductorDescent.Interval.Triad

universe u v

open Finset

/-- Interpretation in the quotient by the ternary polynomial. -/
@[expose]
noncomputable def value (x : K) : R := eval (poly x.val)

theorem value_zero : value 0 = 0 := by
  change eval (poly 728) = 0
  rw [show poly 728 = 0 by decide +kernel, eval_zero]

theorem value_power (n : ℕ) : value (power n) = g^n := by
  induction n with
  | zero =>
    change eval (poly 0) = g ^ 0
    rw [show poly 0 = 1 by decide +kernel, eval_one, pow_zero]
  | succ n ih =>
    rw [pow_succ, ← ih]
    let i : Fin 728 := ⟨n % 728, Nat.mod_lt _ (by decide)⟩
    change eval (poly ((n+1)%728)) = eval (poly i.val) * g
    rw [← eval_step, cycle]
    congr 2
    exact (Nat.mod_add_mod _ _ _).symm

theorem value_one : value 1 = 1 := (value_power 0).trans (pow_zero _)

theorem period : g ^ 728 = 1 := (value_power _).symm.trans value_one

theorem at_power {x : K} (nz : x.val ≠ 728) : value x = g ^ x.val := by
  have eq : power x.val = x := by
    have lt := lt_of_le_of_ne x.bound nz
    cases x
    simp only [power, K.mk.injEq]
    exact Nat.mod_eq_of_lt lt
  exact (congrArg value eq.symm).trans (value_power _)

theorem value_mul (x y : K) : value (x * y) = value x * value y := by
  change value (if x.val = 728 ∨ y.val = 728 then 0 else power (x.val + y.val)) = _
  split
  next h =>
    rcases h with a | b
    · rw [eq_zero.mp a, value_zero, zero_mul]
    rw [eq_zero.mp b, value_zero, mul_zero]
  next h =>
    obtain ⟨l, r⟩ := not_or.mp h
    rw [value_power, at_power l, at_power r, pow_add]

theorem value_zech (i : Fin 728) :
    (if zech i.val = 728 then (0 : R) else g ^ zech i.val) = g ^ i.val + 1 := by
  obtain ⟨le, eq, _⟩ := zech_check i
  have pow : eval (poly i.val) = g ^ i.val := by
    have a := value_power i.val
    rwa [value, power_val i.isLt] at a
  rw [← pow, ← eval_bump, ← eq]
  split
  next e => rw [e]; exact value_zero.symm
  next e =>
    have a := value_power (zech i.val)
    rw [value, power_val (lt_of_le_of_ne le e)] at a
    exact a.symm

theorem value_neg (x : K) : value (-x) = -value x := by
  have e := value_zech 364
  rw [ite_eq_left (by decide +kernel)] at e
  change value (x * power 364) = _
  rw [value_mul, value_power,
    show g ^ 364 = -1 from eq_neg_of_add_eq_zero_left e.symm, mul_neg_one]

end ConductorDescent.Interval.Triad
