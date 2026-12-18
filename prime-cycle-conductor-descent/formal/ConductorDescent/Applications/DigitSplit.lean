module

public import ConductorDescent.Applications.DigitRays

/-!
# Splitting triangular products at the unknown block

Partition a quadratic into terms of degrees two, one and
zero in the first k coordinates. The remaining e entries
are parameters.
-/

public section

namespace ConductorDescent.DigitCheck

variable {w p d n k e : ℕ} {z y : Word}

/-- Sum of the indicated products of the coordinates. -/
@[expose]
def triangular (w p n : ℕ) (f : Lanes) (y : Word) : ZMod 5 :=
  ∑ i ∈ Finset.range n,
    ∑ j ∈ Finset.range (i + 1), coeff w p (triangle i + j) f * (y i * y j)

theorem Products.triangular (h : Products d z y) (hn : n ≤ d) (w p : ℕ) (f : Lanes) :
    score w p (triangle n) f z = DigitCheck.triangular w p n f y := by
  induction n with
  | zero => simp [score, triangle, DigitCheck.triangular]
  | succ n ih =>
    rw [score, triangle, Finset.sum_range_add, ← score, ih (by omega)]
    conv_rhs => rw [DigitCheck.triangular, Finset.sum_range_succ]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j hj => ?_)
    rw [h n hn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- Coordinates of the unknown part with a homogenizing last entry. -/
@[expose]
def augment (k : ℕ) (y : Word) : Word := fun i => if i = k then 1 else y i

/-- Terms linear in the initial k coordinates. -/
@[expose]
def crossTerms (w p k e : ℕ) (f : Lanes) (y : Word) : ZMod 5 :=
  ∑ j ∈ Finset.range k, (∑ i ∈ Finset.range e,
      coeff w p (triangle (k + i) + j) f * y (k + i)) * y j

/-- Terms constant when the tail is fixed. -/
@[expose]
def highTerms (w p k e : ℕ) (f : Lanes) (y : Word) : ZMod 5 :=
  ∑ i ∈ Finset.range e, ∑ j ∈ Finset.range (i + 1),
    coeff w p (triangle (k + i) + (k + j)) f * (y (k + i) * y (k + j))

theorem Products.split (h : Products (k + e) z y) (w p : ℕ) (f : Lanes) :
    score w p (triangle (k + e)) f z =
      score w p (triangle k) f z + (crossTerms w p k e f y + highTerms w p k e f y) := by
  rw [h.triangular le_rfl, h.triangular (Nat.le_add_right _ _), DigitCheck.triangular,
    Finset.sum_range_add, crossTerms, highTerms]
  conv_rhs =>
    rhs
    lhs
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [Nat.add_assoc k i 1, Finset.sum_range_add]

end ConductorDescent.DigitCheck
