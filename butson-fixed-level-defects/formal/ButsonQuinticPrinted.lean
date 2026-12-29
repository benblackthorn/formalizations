module

public import ButsonQuinticStatements

/-! The printed N-squared normalization for the order-25 block family. -/


public section

open scoped Butson.DisplayNumerals

namespace Butson.Quintic

open Filter
open scoped Topology

/-- The order of the ordinary word of height r, read as a real number. -/
@[expose] noncomputable def wordSize (r : ℕ) : ℝ := 25 ^ r

/-- A full absolute gap divided by the square of the order. -/
@[expose] noncomputable def printedGap (P : Profile) (r : ℕ) : ℝ :=
  |R P r - S P r| / (wordSize r) ^ 2

/-- The two densities, the rational share before and after dephasing,
and maximal limiting absolute gap among arbitrary five-block profiles. -/
@[expose] def quinticProposition : Prop :=
  Tendsto (fun r => R J r / (wordSize r) ^ 2) atTop (𝓝 (1 / 10)) ∧
  Tendsto (fun r => S J r / (wordSize r) ^ 2) atTop (𝓝 (1 / 6635520)) ∧
  Tendsto (fun r => S J r / R J r) atTop (𝓝 (1 / 663552)) ∧
  (∀ o : ∀ r : ℕ, Fin r → Index,
    (∀ᶠ r in atTop, 0 < R' J r (o r)) ∧
    Tendsto (fun r => S' J r (o r) / R' J r (o r)) atTop (𝓝 (1 / 663552))) ∧
  ∀ P : Profile, ∃ a b : ℝ,
    Tendsto (printedGap P) atTop (𝓝 a) ∧ Tendsto (printedGap J) atTop (𝓝 b) ∧ a ≤ b

end Butson.Quintic
