module

public import BHP7QuadraticStatement
public import BHP3DisplayStatement

public section

open scoped Butson.DisplayNumerals

noncomputable section

namespace BHP7Printed
open BHP7Quadratic (Axis product realHadamard marked)

/-- Precise marked defect formulas and a specified least level for the product. -/
@[expose] def atMark (k : ℕ) {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (a : Axis m) : Prop :=
  let A := product K
  let N := Fintype.card (Axis m)
  IsLeast (BHP3Printed.levels A) k ∧ N = 6*m ∧
  marked Complex.ofRealHom A a = 10*m^2 - 7*m + 1 ∧
  marked (Rat.castHom ℂ) A a = 7*m^2 - 7*m + 1 ∧
  N^2 = 12 * (marked Complex.ofRealHom A a - marked (Rat.castHom ℂ) A a)

/-- Product conclusions at level `k` for general real factors and dyadic examples. -/
@[expose] def atLevel (k : ℕ) : Prop :=
  (∀ (m : ℕ) (hm : 0 < m) (K : Matrix (Fin m) (Fin m) ℝ),
    realHadamard K → atMark k K (⟨0,hm⟩,0)) ∧
  ∀ r : ℕ, ∃ K : Matrix (Fin (2^r)) (Fin (2^r)) ℝ,
    realHadamard K ∧ atMark k K (0,0)

/-- Proposition 7 gives exact level eight and dephased gap `N²/12` at product order `N`. -/
@[expose] def statement : Prop := atLevel 8

end BHP7Printed
