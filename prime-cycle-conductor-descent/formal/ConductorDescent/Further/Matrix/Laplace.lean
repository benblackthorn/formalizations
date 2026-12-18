module

public import ConductorDescent.Further.Matrix.Odd
public import ConductorDescent.Further.Matrix.Pascal
public import ConductorDescent.Statements.ComparisonMatrices

/-!
# Counting mixed rows

Each side of the completed square has l columns. The mixed rows must
supply exactly those missing on each side after assigning the pure rows.
-/

public section

namespace ConductorDescent.Further.Minors

open Matrix

variable {d : ℤ} {l c : ℕ}


/-- The signed expansion of a square completion, with its row counts. -/
@[expose]
def Split (d : ℤ) (l c : ℕ) : Prop :=
  ∃ a b u v : ℕ, a + u = l ∧ b + v = l ∧ u + v = c ∧
    Factors d (c.choose u) a b

theorem Split.weight (h : Split d l c) {m n : ℕ}
    (bound : ∀ i, m * c.choose i ≤ n * 2 ^ c) :
    m * d.natAbs ≤ n * 2 ^ (l+l) := by
  obtain ⟨a, b, u, v, hu, hv, hc, f⟩ := h
  refine (Nat.mul_le_mul_left _ f.size).trans ?_
  rw [← mul_assoc, show l+l = c + (a+b) by omega, pow_add 2 c, ← mul_assoc n]
  exact Nat.mul_le_mul_right _ (bound _)

theorem Split.half (h : Split d (l+1) c) (cross : 1 ≤ c) :
    d.natAbs ≤ 2 * (2 ^ l) ^ 2 := by
  have e := h.weight (m := 2) (n := 1) fun i => by simpa using half_share cross i
  rw [one_mul, pow_add, pow_succ, mul_mul_mul_comm, ← sq] at e
  omega

theorem Split.many (h : Split d (l+1) c) (cross : 3 ≤ c) :
    2 * d.natAbs ≤ 3 * (2 ^ l) ^ 2 := by
  have e := h.weight (three_eighths cross)
  rw [pow_add, pow_succ] at e
  rw [mul_mul_mul_comm, ← sq] at e
  omega

end ConductorDescent.Further.Minors
