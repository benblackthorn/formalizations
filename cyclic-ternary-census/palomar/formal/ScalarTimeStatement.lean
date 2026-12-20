module

public import CensusDefinitions

public section

namespace Census.TimeNorm

open Finset
open scoped BigOperators QuadraticAlgebra

/-- A cyclic row of Eisenstein integers. -/
abbrev Series (n : ℕ) := ZMod n → IntegralEisenstein

variable {n : ℕ} [NeZero n]

/-- Cyclic convolution in the integral group ring. -/
@[expose] def conv (f g : Series n) : Series n := fun r => ∑ j, f j * g (r-j)

/-- Reverse time without changing the coefficients. -/
@[expose] def rev (f : Series n) : Series n := fun j => f (-j)

/-- Conjugate the coefficients without reversing time. -/
@[expose] def cj (f : Series n) : Series n := fun j => star (f j)

/-- The coefficient at r uses the conjugated site j-r. -/
@[expose] def corr (f : Series n) : Series n := conv f (rev (cj f))

/-- Dividing a ternary letter minus one by one minus a primitive cube root. -/
@[expose] def reduced (a : Word n) : Series n := fun j =>
  if a j = 0 then 0 else if a j = 1 then -1 else ⟨-1,-1⟩

/-- The residual correlation of a possible mate in the reduced coordinates. -/
@[expose] def residualSeries (m : ℤ) (a : Word n) (r : ZMod n) : IntegralEisenstein :=
  (if r = 0 then 2*(m:IntegralEisenstein) else 0) - corr (reduced a) r

/-- First coordinate of U convolved with its coefficient conjugate, minus m at each site. -/
@[expose] def scalarRow (m : ℤ) (b : Word n) (r : ZMod n) : ℤ :=
  (conv (reduced b) (cj (reduced b)) r).re - m

/-- The scalar row sums to m, and its cyclic autocorrelation equals the prescribed profile at
each lag. -/
@[expose] def MatchesProfile (m : ℤ) (b : Word n) (h : Series n) : Prop :=
  (∑ j, scalarRow m b j) = m ∧ ∀ r : ZMod n,
    (↑(∑ j, scalarRow m b j * scalarRow m b (j-r)) : IntegralEisenstein) =
      conv h (rev h) r - 3*(m:IntegralEisenstein)^2*(m-1)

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
