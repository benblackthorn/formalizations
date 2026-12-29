module

public import RFT31EligibleStatement
public import Mathlib.SetTheory.Cardinal.Finite

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NamedNine

open NinthFibre CyclicFibre

/-- All images of the actual three families of labelled sources. -/
abbrev ListedItem := {y : Pair // ∃ r : Input, ReaderSame (entry r) y}

/-- Equivalence on listed pairs under the reader convention. -/
abbrev readRelation (x y : ListedItem) : Prop := ReaderSame x.val y.val

/-- Quotient of the listed pairs by their move relation. -/
abbrev ListedClasses := Quot readRelation

/-- Roster indices in a given half-open interval. -/
abbrev band (lo hi : ℕ) := {k : Index // lo ≤ k.val ∧ k.val < hi}

/-- Indices below 32 other than nine. -/
abbrev smallGood := {k : Index // k.val < 32 ∧ k.val ≠ 9}

/-- Cardinalities of the 207 inputs, 49 classes and specified sublists. -/
@[expose] def readerCounts : Prop :=
  Nat.card Input = 207 ∧ Nat.card ListedClasses = 49 ∧
    Nat.card (band 0 32) = 32 ∧ Nat.card smallGood = 31 ∧
    Nat.card (band 32 48) = 16 ∧ Nat.card (band 48 49) = 1 ∧
    Nat.card (band 32 49) = 17

/-- The common time action and the two original labelled words are retained. -/
@[expose] def namedLabels : Prop :=
  (∃ e : ListedClasses ≃ Index, ∀ (x : ListedItem) (k : Index),
    e (Quot.mk readRelation x) = k ↔ ReaderSame (key k) x.val) ∧
  (∀ k : Index,
    ((∃ i, ReaderSame (ternary i) (key k)) ↔ k.val < 32) ∧
    ((∃ p u, ReaderSame (specialization p u) (key k)) ↔
      32 ≤ k.val ∧ k.val < 48) ∧
    (ReaderSame rigid (key k) ↔ k.val = 48) ∧
    (∀ b, Primitive (key k b) ↔ 32 ≤ k.val))

/-- Both time-zero normalizations, the actual partner and the whole set
of dephased torsion mates. The unknown conductor has no upper cutoff. -/
@[expose] def allConductors (y : Pair) : Prop :=
  ∀ (b : Bool) (ξ : ℂ), IsPrimitiveRoot ξ 9 →
    let a := row (y b) ξ
    let m := row (y (!b)) ξ
    a 0 = 1 ∧ m ∈ torsionMates a ∧ (torsionMates a).Finite

/-- Ninth-root bullet of the fixed-shore theorem. Key 9 has a torsion
conclusion, not an assertion of full-fibre finiteness or infinitude. -/
@[expose] def namedNinth : Prop :=
  readerFinite ∧ readerCounts ∧ namedLabels ∧
  (∀ (k : Index) (y : Pair), ReaderSame (key k) y →
    allConductors y ∧ (k.val ≠ 9 → fixedClass y)) ∧
  (∀ (r : Input) (y : Pair), ReaderSame (entry r) y →
    allConductors y ∧ (r ≠ .ternary 9 → fixedClass y))

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NamedNine
