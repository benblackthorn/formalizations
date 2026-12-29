module

public import Cyc22DigitsLabelCentralFlatQuadSevenLeading
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorial.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Sixth

/-- Second and third power sums and product, all after centering. -/
structure Triple where
  /-- Quadratic moment parameter of the quartic. -/
  q : F
  /-- Cubic moment parameter of the quartic. -/
  u : F
  /-- Constant term parameter of the quartic. -/
  e : F

/-- Field average of the selected residue set. -/
abbrev average (X : Keys) := (∑ x ∈ X, x) / (X.card : F)

/-- Second and third centered power sums and the centered product. -/
abbrev dataAt (X : Keys) : Triple :=
  ⟨∑ x ∈ X, (x-average X)^2,∑ x ∈ X, (x-average X)^3,∏ x ∈ X, (x-average X)⟩

/-- Moment triple with cubic parameter negated. -/
abbrev Triple.reverse (A : Triple) : Triple := ⟨A.q,-A.u,A.e⟩

/-- Normalized four-by-four exponential determinant through six.
No value past six is used. Mixed fourth coefficient is 3. -/
@[expose] def schur (A B : Triple) : ℕ → F
  | 0 => 1
  | 1 => 0
  | 2 => 7*A.q*B.q
  | 3 => 4*A.u*B.u
  | 4 => (3*A.q^2+3*A.e)*B.q^2 + (3*A.q^2+4*A.e)*B.e
  | 5 => 9*A.q*A.u*B.q*B.u
  | 6 =>
      A.q^3*(2*B.q^3+7*B.q*B.e) +
      A.u^2*(9*B.u^2+5*B.q*B.e) +
      A.q*A.e*(7*B.q^3+5*B.u^2+6*B.q*B.e)
  | _ => 0

/-- Coefficient convolution at degree n. -/
abbrev times (p q : ℕ → F) (n : ℕ) : F :=
  ∑ i ∈ Finset.range (n+1), p i * q (n-i)

/-- Coefficient of order n in the formal exponential phase. -/
abbrev phase (x : F) (n : ℕ) : F := x^n / (n.factorial : F)

/-- The second row set has the opposite character. The same
extra nodes are adjoined to the two frequency sets. -/
abbrev pairTerm (A B : Triple) (delta : F) (D J Z : Keys) : ℕ → F :=
  times (phase (-delta * Low.total Z))
    (times (schur A (dataAt ((J \ D) ∪ Z))) (schur B.reverse (dataAt ((D \ J) ∪ Z))))

/-- Subset weight multiplied by signs on distinguished nodes. -/
abbrev kernel (D J Z : Keys) : F :=
  (∏ v ∈ Z, if v ∈ Low.nodes D J then (-1:F) else 1) * Low.weight (Low.fixed D J) Z

/-- Auxiliary subsets of the complement filling the four positions. -/
abbrev extras (D J : Keys) :=
  Finset.powersetCard (4-(J \ D).card) (Low.fixed D J)ᶜ

/-- Kernel-weighted moment sum over the admissible auxiliary subsets. -/
abbrev moment (A B : Triple) (delta : F) (D J : Keys) (n : ℕ) : F :=
  ∑ Z ∈ extras D J, kernel D J Z * pairTerm A B delta D J Z n

/-- The common exponential from the two fixed frequency
sums has been divided out. The ordered discriminant in
Low.weight is minus the usual square for two extra nodes. -/
abbrev Law (q : C22ProjectiveRoot) : Prop :=
  ∀ {Y T D J : Keys}, Frame Y T D J → Singular q Y T D J →
    ∀ n : ℕ, n ≤ 6 →
      moment (dataAt Y) (dataAt T) (average T - average Y) D J n = 0

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
