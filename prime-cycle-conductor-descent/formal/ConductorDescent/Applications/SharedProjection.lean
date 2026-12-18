module

public import ConductorDescent.Basic.BitColumns
public import ConductorDescent.Applications.SharedPrefix
public import ConductorDescent.Applications.SparseSums

/-!
# Separating the shared and private signs

Keep one coefficient for each shared position. The remaining
positions may be signed independently for each equation. Every
actual solution gives a permitted private sum in each equation.
-/

public section

namespace ConductorDescent.SharedSigns

open DigitCheck

open SparseRows (scalar scan attainable)

/-- Coefficients in slot order. -/
@[expose]
def coefficients (w : ℕ) (f : ℕ → ℕ) (s : ℕ → Lanes) (j : ℕ) :=
  total (fun i => retain (slot w f j i) (s i)) 58

/-- Remove the shared positions from an equation. -/
@[expose]
def privatePart (w d : ℕ) (f : ℕ → ℕ) (s : ℕ → Lanes) (i : ℕ) :=
  retain (DigitCheck.mask w ^^^ taken w d f i) (s i)

/-- The private terms must cancel the constant and the shared terms. -/
@[expose]
def required (p d : ℕ) (z : Lanes) (u : ℕ → Lanes) (y : Word) : ZMod 5 :=
  z.atBit p + scalar p d u y

variable {p w d : ℕ} {f : ℕ → ℕ} {s : ℕ → Lanes} {x : Word}

private theorem contribution (hp : p < w) :
    scalar p d (coefficients w f s) (selected (maskColumn f p) x) =
      ∑ i ∈ Finset.range 58, if (taken w d f i).testBit p then (s i).atBit p * x i else 0 := by
  simp only [scalar, coefficients, at_total, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases h : maskColumn f p i = true
  · simp only [at_retain, slot_bit hp, taken_bit hp, h, true_and, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_range, selected_eq (Finset.mem_range.mp hi) h]
  simp [at_retain, slot_bit hp, taken_bit hp, h]

theorem private_sum (hp : p < w) (ha : x 58 = 1)
    (hz : scalar p 59 s x = 0) (f : ℕ → ℕ) (d : ℕ) :
    scalar p 58 (privatePart w d f s) x =
      -required p d (s 58) (coefficients w f s) (selected (maskColumn f p) x) := by
  rw [required, contribution hp, eq_neg_iff_add_eq_zero]
  rw [scalar, Finset.sum_range_succ, ha, mul_one] at hz
  rw [add_comm ((s 58).atBit p), ← add_assoc]
  refine Eq.trans ?_ hz
  apply congrArg (· + (s 58).atBit p)
  rw [scalar, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [privatePart, at_retain, Nat.testBit_xor, mask_bit hp]
  cases (taken w d f i).testBit p <;> simp

theorem permitted (hp : p < w) (ha : x 58 = 1)
    (hs : ∀ i, x i = 1 ∨ x i = -1) (hz : scalar p 59 s x = 0)
    (f : ℕ → ℕ) (d : ℕ) :
    (scan w (privatePart w d f s) 58
      (-required p d (s 58) (coefficients w f s) (selected (maskColumn f p) x)).val).testBit p =
      true := by
  rw [← private_sum hp ha hz]
  exact attainable hp (fun i _ => hs i)

end ConductorDescent.SharedSigns
