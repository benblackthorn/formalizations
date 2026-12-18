module

public import ConductorDescent.Census24.OddLinear
public import ConductorDescent.Census24.Storage

/-!
# Testing a proposed linear combination

Store 68 natural coefficients at a fixed stride. A checked
combination is a valid linear equation over every prime field
whose characteristic divides the common modulus.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Linear

/-- Coefficient j of an integer list written in base 2^36. -/
@[expose]
def part (c j : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight c (Nat.mul 36 j)) 68719476735

/-- A dot product with one column of the constraint matrix. -/
def accumulate (p : Census.Words) (c : ℕ) (r : Bool) (i : ZMod 24) : ℕ → ℕ
  | 0 => 0
  | j+1 => Nat.add (accumulate p c r i j) (Nat.mul (part c j) (entry p j r i))

/-- All twenty-four dot products for one row, in 80-bit blocks. -/
@[expose]
def together (p : Census.Words) (c : ℕ) (r : Bool) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let m := Census24.table 80 (fun i => entry p j r i) 0 24
    Nat.add (together p c r j) (Nat.mul (part c j) m)

/-- The resulting coefficient on a site. -/
@[expose]
def coeff (p : Census.Words) (c : ℕ) (r : Bool) (i : ZMod 24) :=
  Nat.mod (fetch 80 (together p c r 68) i.val) base

private theorem small (p : Census.Words) (j : ℕ) (r : Bool) (i : ZMod 24) :
    entry p j r i ≤ 2^36 := by
  unfold entry mass lag base
  split_ifs <;> omega

private theorem bound (p : Census.Words) (c : ℕ) (r : Bool) (i : ZMod 24) (n : ℕ) :
    accumulate p c r i n ≤ n*(2^36*2^36) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    change accumulate p c r i j + part c j * entry p j r i ≤ _
    have hc : part c j ≤ 2^36 := by
      change fetch 36 c j ≤ 2^36
      rw [fetch_div]
      exact (Nat.mod_lt _ (by decide)).le
    rw [Nat.succ_mul]
    exact Nat.add_le_add ih (Nat.mul_le_mul hc (small p j r i))

private theorem linear (f g : ℕ → ℕ) (d i n : ℕ) :
    Census24.table 80 (fun j => f j + d*g j) i n =
      Census24.table 80 f i n + d*Census24.table 80 g i n := by
  induction n generalizing i with
  | zero => simp [Census24.table]
  | succ n ih =>
    have hs (u : ℕ → ℕ) : Census24.table 80 u i (n+1) =
        u i + (Census24.table 80 u (i+1) n <<< 80) := rfl
    simp only [hs, ih, Nat.shiftLeft_eq, mul_add, add_mul, mul_assoc]
    exact add_add_add_comm ..

private theorem agreed (p : Census.Words) (c : ℕ) (r : Bool) (n : ℕ) :
    together p c r n = Census24.table 80 (fun i => accumulate p c r i n) 0 24 := by
  induction n with
  | zero =>
    have he (m i : ℕ) : Census24.table 80 (fun _ => 0) i m = 0 := by
      induction m generalizing i with
      | zero => rfl
      | succ m ih => simp [Census24.table, ih]
    exact (he _ _).symm
  | succ j ih =>
    have hh (i : ℕ) : accumulate p c r i (j+1) =
        accumulate p c r i j + part c j * entry p j r i := rfl
    simp only [together, ih, hh, linear]
    rfl

private theorem decode (p : Census.Words) (c : ℕ) (r : Bool) (i : ZMod 24) :
    fetch 80 (together p c r 68) i.val = accumulate p c r i 68 := by
  have hb (j : ℕ) : accumulate p c r j 68 < 2^80 :=
    lt_of_le_of_lt (bound _ _ _ _ _) (by decide)
  rw [agreed, fetch_table _ 0 hb (ZMod.val_lt i), zero_add, ZMod.natCast_zmod_val]

variable {q : ℕ} {p : Census.Words} {a b : Assignment q}

private theorem sum_accumulate (hq : q ∣ base) (h : Fits p a b) (c n : ℕ) :
    (∑ i, ↑(accumulate p c false i n) * a i) +
    (∑ i, ↑(accumulate p c true i n) * b i) = 0 := by
  induction n with
  | zero => simp [accumulate]
  | succ j ih =>
    have hm := congrArg (fun x => (↑(part c j) : ZMod q) * x) (equation hq h j)
    simp only [mul_add, mul_sum, ← mul_assoc, mul_zero] at hm
    have he (r : Bool) (i : ZMod 24) : accumulate p c r i (j+1) =
        accumulate p c r i j + part c j * entry p j r i := rfl
    simp only [he, Nat.cast_add, Nat.cast_mul, add_mul, sum_add_distrib]
    rw [add_add_add_comm, ih, hm, zero_add]

theorem valid (hq : q ∣ base) (h : Fits p a b) (c : ℕ) :
    (∑ i, ↑(coeff p c false i) * a i) + (∑ i, ↑(coeff p c true i) * b i) = 0 := by
  have he (r : Bool) (i : ZMod 24) : (↑(coeff p c r i) : ZMod q) =
      ↑(accumulate p c r i 68) := by
    rw [coeff, decode, ZMod.natCast_eq_natCast_iff]
    exact (Nat.mod_modEq _ base).of_dvd hq
  simp only [he]
  exact sum_accumulate hq h c 68

end Linear

end ConductorDescent.Census24.OddLabels
