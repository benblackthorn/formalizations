module

public import ConductorDescent.Interval.Small.Nine.Inventory
public import ConductorDescent.SmallNorm.EightArrays
public import ConductorDescent.SmallNorm.LagWeights
import ConductorDescent.SmallNorm.Generators

/-!
# Occurrence numbers and the three cosets of a short row
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}
variable {ξ a b : ℂ}

/-- The two non-base representatives can be unused. -/
@[expose]
def Apart (a b : ℂ) : Prop := a ^ 105 ≠ 1 ∧ b ^ 105 ≠ 1 ∧ a ^ 105 ≠ b ^ 105

/-- Choose 1, a or b as the representative of the indicated coset. -/
@[expose]
noncomputable def base (a b : ℂ) (g : ℕ) : ℂ := if g = 0 then 1 else if g = 1 then a else b

/-- Decode i using its quotient by 105 for the coset and its remainder for the exponent. -/
@[expose]
noncomputable def read (ξ a b : ℂ) (i : ℕ) : ℂ :=
  base a b (i / 105) * ξ ^ (i % 105)

/-- An entry of index i is the ith occurrence, even when letters coincide. -/
@[expose]
noncomputable def bag (ξ a b : ℂ) (w : ℕ → ℕ) : Multiset ℂ :=
  rowBag (fun i : Fin 9 => read ξ a b (w i.val))

theorem Apart.inject {i j : ℕ} (h : Apart a b) (hi : i < 3) (hj : j < 3)
    (eq : base a b i ^ 105 = base a b j ^ 105) : i = j := by
  obtain ⟨aa, bb, ab⟩ := h
  interval_cases i <;> interval_cases j <;> simp [base] at * <;> grind

theorem spare (ne : a ≠ 0) (out : a ^ 105 ≠ 1) : Apart a 0 := by
  exact ⟨out, by simp, by simpa using pow_ne_zero 105 ne⟩

theorem unused : Apart (-1) 0 := spare (by norm_num) (by norm_num)

/-- Once its coset is fixed, a p-cycle has m = 105 / p possible rotations. -/
theorem rotation (h : IsPrimitiveRoot ξ 105) (pp : p.Prime) (step : p * m = 105)
    (na : a ≠ 0) (nb : b ≠ 0) (same : a ^ 105 = b ^ 105) :
    ∃ i < m, cycleBag p b = cycleBag p (a * ξ ^ i) := by
  have pos : 0 < m := Nat.pos_of_ne_zero (by intro e; simp [e] at step)
  have div : (b / a) ^ 105 = 1 := by rw [div_pow, same, div_self (pow_ne_zero _ nb)]
  obtain ⟨n, _, e⟩ := h.eq_pow_of_pow_eq_one div
  refine ⟨n % m, Nat.mod_lt n pos, Eight.cycle_by_power pp nb
    (mul_ne_zero na (pow_ne_zero _ (h.ne_zero (by decide)))) ?_⟩
  have stable : (ξ ^ (n % m)) ^ p = (ξ ^ n) ^ p := by
    rw [pow_right_comm, mod_power (h.pow (by decide) step.symm), pow_right_comm]
  rw [mul_pow, stable, e, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ na)]

theorem inside (h : IsPrimitiveRoot ξ 105) (pp : p.Prime) (step : p * m = 105)
    (na : a ≠ 0) (ha : a ^ 105 = 1) :
    ∃ i < m, cycleBag p a = cycleBag p (ξ ^ i) := by
  simpa only [one_mul] using rotation h pp step one_ne_zero na ((one_pow _).trans ha.symm)

theorem read_base (ξ a b : ℂ) {i : ℕ} (hi : i < 105) :
    read ξ a b i = ξ ^ i := by
  simp [read, base, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]

theorem read_add (ξ a b : ℂ) {i j m : ℕ}
    (hs : i % 105 < m) (hj : m + j ≤ 105) :
    read ξ a b (i + j) = read ξ a b i * ξ ^ j := by
  have eq : (i + j) / 105 = i / 105 := by omega
  have rest : (i + j) % 105 = i % 105 + j := by omega
  rw [read, read, eq, rest, pow_add, mul_assoc]

theorem read_first (ξ a b : ℂ) : read ξ a b 105 = a := by simp [read, base]
theorem read_second (ξ a b : ℂ) : read ξ a b 210 = b := by simp [read, base]

end ConductorDescent.Interval.Small.NineSites
