module

public import CensusDefinitions

public section

namespace Census.TimeNorm

open Finset
open scoped BigOperators QuadraticAlgebra

variable {n : ℕ} [NeZero n]

/-- The integer row gives every coefficient of the centered convolution. -/
@[expose] def ScalarIntegrality : Prop :=
  ∀ (n : ℕ) [NeZero n] (m : ℤ), (n : ℤ) = 3*m-1 →
  ∀ b : Word n, (∑ j, integralLetter (b j)) = -1 →
  ∀ i : ZMod n, (scalarRow m b i : IntegralEisenstein) =
    conv (reduced b) (cj (reduced b)) i - (m : IntegralEisenstein)

/-- Each coefficient of the centered correlation equals the residual from the other word. -/
@[expose] def ScalarComplement : Prop :=
  ∀ (n : ℕ) [NeZero n] (m : ℤ), (n : ℤ) = 3*m-1 →
  ∀ a b : Word n, (∑ j, integralLetter (a j)) = -1 →
    (∑ j, integralLetter (b j)) = -1 → Pair a b →
  ∀ i : ZMod n, corr (reduced b) i - 2*(m : IntegralEisenstein) = residualSeries m a i

/-- Scalar norm identities for a word by itself and for a word in a native pair. -/
@[expose] def ScalarTimeIdentity : Prop :=
  ∀ (n : ℕ) [NeZero n] (m : ℤ), (n : ℤ) = 3*m-1 →
  (∀ b : Word n, (∑ j, integralLetter (b j)) = -1 →
    MatchesProfile m b (fun i => corr (reduced b) i - 2*(m:IntegralEisenstein))) ∧
  ∀ (a b : Word n), (∑ j, integralLetter (a j)) = -1 →
    (∑ j, integralLetter (b j)) = -1 → Pair a b → MatchesProfile m b (residualSeries m a)

/-- The letters of a word as coefficients in the Eisenstein group ring. -/
@[expose] def lettersOf (w : Word n) : Series n := fun j => integralLetter (w j)

/-- The sum of the ordinary squared complex magnitudes, computed in the integers. -/
@[expose] def energy (f : Series n) : ℤ := ∑ i, (f i).norm

end Census.TimeNorm
