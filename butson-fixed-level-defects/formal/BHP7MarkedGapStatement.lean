module

public import BHP7QuadraticStatement

public section

/- The marked gap uses the order-six array, product coordinates, axes and
   real Hadamard predicate from BHP7QuadraticStatement. -/
namespace BHP7Quadratic.MarkedGap

variable {m : ℕ}

/-- Exact level, both dephased dimensions and their quadratic gap at the specified anchor. -/
@[expose] def conclusionAt (K : Matrix (Fin m) (Fin m) ℝ) (a : Axis m) : Prop :=
  let A := product K
  let N := Fintype.card (Axis m)
  IsLeast (attainable A) 8 ∧ N = 6*m ∧
  marked Complex.ofRealHom A a = 10*m^2 - 7*m + 1 ∧
  marked (Rat.castHom ℂ) A a = 7*m^2 - 7*m + 1 ∧
  N^2 = 12 * (marked Complex.ofRealHom A a - marked (Rat.castHom ℂ) A a)

/-- Marked quadratic gap for real Hadamard factors, including all dyadic orders. -/
@[expose] def claim : Prop :=
  (∀ (m : ℕ) (hm : 0 < m) (K : Matrix (Fin m) (Fin m) ℝ),
    realHadamard K → conclusionAt K (⟨0,hm⟩,0)) ∧
  ∀ r : ℕ, ∃ K : Matrix (Fin (2^r)) (Fin (2^r)) ℝ,
    realHadamard K ∧ conclusionAt K (0,0)

end BHP7Quadratic.MarkedGap
