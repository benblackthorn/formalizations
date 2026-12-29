module

public import BHP8ArrayGeometry
public import BHT11AmplifyStatement
public import Mathlib.Data.Fin.VecNotation

public section

noncomputable section

namespace BHStraight

open BHPrintedPair.P8 (base atFirst)
open BHT11Amplify (hadamard)
open scoped ComplexConjugate

/-- The binary generator at the order-six matrix, in the printed row and column order. -/
@[expose] def generator : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of ![![0, 0, 0, 0, 0, 0],
              ![0, 0, 0, 0, 0, 0],
              ![0, 0, 0, 1, 1, 0],
              ![0, 0, 1, 1, 1, 1],
              ![0, 0, 1, 1, 1, 1],
              ![0, 0, 0, 1, 1, 0]]

/-- The same generator as a real phase velocity. -/
@[expose] def speed : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => algebraMap ℚ ℝ (generator i j)

/-- Entrywise rotation of the opening matrix at the real velocity X. -/
@[expose] def motion (X : Matrix (Fin 6) (Fin 6) ℝ) (t : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j => base i j * Complex.exp (Complex.I * (t : ℂ) * (X i j : ℂ))

/-- The rational dephased tangent is the displayed line. Equal-frequency groups cancel.
    Every real multiple integrates for all time, and any dephased straight velocity
    preserving the Hadamard condition on a nonempty open interval is on this line. -/
@[expose] def claim : Prop :=
  generator 2 3 = 1 ∧
  (∀ Y, Y ∈ atFirst (Rat.castHom ℂ) base 0 ↔ ∃ c : ℚ, Y = c • generator) ∧
  (∀ i k : Fin 6, i ≠ k → ∀ a : ℝ,
    (∑ j ∈ Finset.univ.filter (fun j => speed i j - speed k j = a),
      base i j * conj (base k j)) = 0) ∧
  (∀ c t : ℝ, hadamard (motion (c • speed) t)) ∧
  ∀ X : Matrix (Fin 6) (Fin 6) ℝ,
    ((∀ i, X i 0 = 0) ∧ (∀ j, X 0 j = 0) ∧
      ∃ l r : ℝ, l < r ∧ ∀ t : ℝ, l < t → t < r → hadamard (motion X t)) ↔
    ∃ c : ℝ, X = c • speed

end BHStraight
end
