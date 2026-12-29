module

public import RFT31PointStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase
open TorsionPoint

/-- The arbitrary mate has no conductor bound and no quotient by shifts. -/
@[expose] def candidates {n : ℕ} [NeZero n] (v : ZMod n → ℂ) : Set (ZMod n → ℂ) :=
  {x | x 0 = 1 ∧ (∀ j, IsOfFinOrder (x j)) ∧
    ∀ h : ZMod n, h ≠ 0 → (∑ j, v (j + h) / v j) + (∑ j, x (j + h) / x j) = -2}

/-- Finiteness of both partner sets for ternary complementary pairs through length 44. -/
@[expose] def ternaryClause : Prop :=
  ∀ (n : ℕ) [NeZero n], n ≤ 44 → ∀ x y : ZMod n → ℂ,
    (∀ j, x j ^ 3 = 1) → (∀ j, y j ^ 3 = 1) →
    (∀ h : ZMod n, h ≠ 0 → (∑ j, x (j + h) / x j) + (∑ j, y (j + h) / y j) = -2) →
      (candidates x).Finite ∧ (candidates y).Finite

/-- Both normalized rows have finite candidate sets containing their partners. -/
@[expose] def fixedRows (X : Point) : Prop :=
  ∀ b, X b 0 = 1 ∧ X (!b) ∈ candidates (X b) ∧ (candidates (X b)).Finite

/-- Fix b. It is the opposite **individual** profile that is prescribed.
The full complex scheme uses the actual reciprocal equations, not their radical. -/
@[expose] def schemes (ω : ℂ) (X : Point) : Prop :=
  ∀ b : Bool,
    let w := weights ω (X (!b))
    X b 0 = 1 ∧ X (!b) ∈ mates (X b) ∧
      BoundaryFibre.finiteFibre (forward ω) (backward ω) w 0 ∧
      (∀ z, z ∈ mates (X b) ↔ unitRow z ∧ z ∈ actual ω w) ∧
      (mates (X b)).Finite ∧ (candidates (X b)).Finite

/-- Complex pair obtained from the phase words using the chosen ninth root. -/
noncomputable abbrev decoded (y : Pair) (ξ : ℂ) : Point :=
  fun b => NinthFibre.row (y b) ξ

/-- All actual reader images; the 31 ternary and 17 primitive classes
are specified by their two separate key intervals. -/
@[expose] def ninthClause : Prop :=
  NamedNine.readerCounts ∧ NamedNine.namedLabels ∧
  ∀ (k : Index) (y : Pair), ReaderSame (key k) y →
  ∀ ξ : ℂ, IsPrimitiveRoot ξ 9 →
    fixedRows (decoded y ξ) ∧
    ((k.val < 32 ∧ k.val ≠ 9) ∨ 32 ≤ k.val →
      ∀ ω : ℂ, IsPrimitiveRoot ω 26 → schemes ω (decoded y ξ))

/-- Theorem 3.1 tests torsion of the point represented by the parameter. -/
@[expose] def onOrbit (F : Presentation) : Prop :=
  ∀ X, inOrbit F X → torsionPair X → fixedRows X

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed
