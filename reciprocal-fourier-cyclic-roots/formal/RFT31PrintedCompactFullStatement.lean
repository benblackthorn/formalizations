module

public import RFT31PrintedCompactStatement
public import RFT31MotionStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

open NinthRoster NinthRoster.LaurentImages TorsionPoint
open RFT31.OriginalTernaryPremises (decoded)
open RFT31.OriginalTernaryPremises.CompactLiteralRoster (compactRoster)

/-- The actual length-26 literal rows are exactly data positions 30 through 61.
The only exceptional reader key is 9, at data position 39. -/
@[expose] def CompactPhysical26Clauses : Prop :=
  (∀ i : Fin 155, (compactRoster i).n = 26 ↔ 29 ≤ i.val ∧ i.val < 61) ∧
    ∀ (k : Fin 32) (ξ : ℂ), ξ ^ 3 = 1 → ξ ≠ 1 →
      let r := compactRoster (Fin.castAdd 94 (Fin.natAdd 29 k))
      ∃ hn : r.n = 26,
        let X : Point := fun b j =>
            RFT31.OriginalTernaryPremises.decoded r ξ b (cast (congrArg ZMod hn.symm) j)
        fixedRows X ∧ (k.val ≠ 9 → ∀ ω : ℂ, IsPrimitiveRoot ω 26 → schemes ω X)

/-- The original data rows numbered 17, 18, 26 and 27, at torsion parameters
and at actual torsion points of their original circle orbits. -/
@[expose] def CompactMarkedOrdinalClauses : Prop :=
  ∀ ζ ω : ℂ, IsPrimitiveRoot ζ 60 → IsPrimitiveRoot ω 26 →
    ∀ i : Fin 29, (i = 16 ∨ i = 17 ∨ i = 25 ∨ i = 26) →
      (∀ t : ℂ, IsOfFinOrder t → schemes ω (supplied (originalDisplay ζ) (.inl i) t)) ∧
        ∀ X, inOrbit (supplied (originalDisplay ζ) (.inl i)) X → torsionPair X → schemes ω X

/-- All original supplied presentations have representatives, and the 18
displayed representatives are distinct under the original signed action. -/
@[expose] def CompactOriginalRosterClauses : Prop :=
  ∀ ζ : ℂ, IsPrimitiveRoot ζ 60 →
    let D := originalDisplay ζ
    (∀ (j k : Target), tracked (D.circle j) (D.circle k) → j = k) ∧
      ∃ f : Origin → Target, Function.Surjective f ∧
        ∀ i, tracked (supplied D i) (D.circle (f i))

/-- The printed statement, with physical reader and original presentation bindings. -/
@[expose] def PrintedCompactFullClauses : Prop :=
  PrintedCompactClauses ∧ CompactPhysical26Clauses ∧
    CompactMarkedOrdinalClauses ∧ CompactOriginalRosterClauses

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered
