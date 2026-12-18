module

public import ConductorDescent.Applications.CensusWords

/-!
# Two invariants of the digit words

The first statistic is a sum over ordered triples of consecutive
digits. It is invariant under translation. For the second, use
a triple weight unchanged by reversal and by scaling the digits.
Sum the products on the two rows over all common unit steps.
-/

public section

namespace ConductorDescent.Census

/-- A record of consecutive triples, invariant under rotation. -/
@[expose]
def tripleSum (w : Word) : ℕ :=
  ∑ x, 2 ^ ((w x).val + 5 * (w (x + 1)).val + 25 * (w (x + 2)).val)

/-- The ordered pair of rotation invariants. -/
@[expose]
def pairKey (P : Words) : ℕ × ℕ := (tripleSum P.1, tripleSum P.2)

/-- The two homogeneous expressions have degrees eight and four.
Nonzero scalings in the field of order five leave both unchanged. -/
@[expose]
def weight (a b c : ZMod 5) : ℕ :=
  2 ^ (((a + c) ^ 2 * a ^ 3 * c ^ 3).val + 5 * ((a + c) * b ^ 3).val)

/-- Weighted triples with a prescribed step. -/
@[expose]
def weighted (w : Word) (m : ZMod 24) : ℕ :=
  ∑ x, weight (w (x - m)) (w x) (w (x + m))

/-- A common-step invariant for the class of a pair. -/
@[expose]
def classKey (P : Words) : ℕ :=
  ∑ m : ZMod 24, if m * m = 1 then weighted P.1 m * weighted P.2 m else 0

theorem weight_scale :
    ∀ k : ZMod 5, k ≠ 0 → ∀ a b c, weight (k * a) (k * b) (k * c) = weight a b c := by
  decide +kernel

theorem weight_swap (a b c : ZMod 5) : weight c b a = weight a b c := by
  rw [weight, weight, add_comm c a, mul_right_comm]

end ConductorDescent.Census
