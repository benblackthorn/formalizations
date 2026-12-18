module

public import ConductorDescent.Further.Matrix.Mono
public import ConductorDescent.Statements.ComparisonMatrices

/-!
# Removing the marked coordinates

The marked slot is indexed by zero. Its evaluation vector vanishes.
Every other slot has a single coefficient one in its own block.
-/

public section

namespace ConductorDescent.Further.Minors

open Matrix

variable {l n : ℕ}


/-- The two disjoint sets of `l` unmarked columns, one set for each row. -/
abbrev Slots (l : ℕ) := Fin l ⊕ Fin l

/-- The evaluation vector of a slot, zero at the mark and a coordinate vector elsewhere. -/
@[expose]
def coefficient : Fin (l+1) → Fin l → ℤ :=
  Fin.cases 0 (fun i => Pi.single i 1)

theorem coefficient_injective : Function.Injective (coefficient (l := l)) := by
  intro i j eq
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j => have := congrFun eq j; simp [coefficient] at this
  | succ i =>
    induction j using Fin.cases with
    | zero => have := congrFun eq i; simp [coefficient] at this
    | succ j =>
      by_cases e : i = j
      · rw [e]
      have t := congrFun eq j
      simp [coefficient, Ne.symm e] at t

theorem coefficient_dot (x : Fin (l+1) → ℤ) (h : x 0 = 0) (i : Fin (l+1)) :
    coefficient i ⬝ᵥ (x ∘ Fin.succ) = x i := by
  induction i using Fin.cases <;> simp [coefficient, h, single_dotProduct]

theorem coefficient_edge (i j : Fin (l+1)) : Edge (coefficient i - coefficient j) := by
  refine ⟨Fin.cases none some i, Fin.cases none some j, fun x => ?_⟩
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [coefficient, sub_dotProduct, single_dotProduct]

/-- The coefficients of an incidence on row `b`, zero when the incidence uses the other row. -/
@[expose]
def side (b : Bool) (e : Incidence (l+1)) : Fin l → ℤ :=
  if e.1 = b then coefficient e.2.1 - coefficient e.2.2 else 0

theorem side_edge (b : Bool) (e : Incidence (l+1)) : Edge (side b e) := by
  unfold side
  split
  · exact coefficient_edge _ _
  exact edge_zero

/-- One of the two column blocks of a comparison. -/
@[expose]
def part (M : Comparisons (l+1) n) (b : Bool) (j : Fin n) : Fin l → ℤ :=
  side b (M j).1 - side b (M j).2

/-- The complete row on unmarked coordinates. -/
@[expose]
def row (M : Comparisons (l+1) n) (j : Fin n) : Slots l → ℤ :=
  Sum.elim (part M false j) (part M true j)

theorem part_cost (M : Comparisons (l+1) n) (b : Bool) (j : Fin n) :
    RowCost True (part M b j) :=
  Or.inr ⟨trivial, _, _, side_edge b (M j).1, (side_edge b (M j).2).neg, sub_eq_add_neg _ _⟩

theorem part_edge (M : Comparisons (l+1) n) (j : Fin n) {b b' : Bool}
    (ne : b ≠ b') (other : part M b' j ≠ 0) : Edge (part M b j) := by
  by_cases first : (M j).1.1 = b
  · have second : (M j).2.1 ≠ b := by
      intro e
      exact other (by simp [part, side, first, e, ne])
    rw [part, show side b (M j).2 = 0 by simp [side, second], sub_zero]
    exact side_edge _ _
  rw [part, show side b (M j).1 = 0 by simp [side, first], zero_sub]
  exact (side_edge _ _).neg

end ConductorDescent.Further.Minors
