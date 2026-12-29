module

public import ShoreSolution
public import RFT31RangeStatement
public import RFT31RosterWitnessRows
import RFT31FurtherOffsets
import RFT31NamedRelation

/-! Test the named ninth-root row and the first length-26 ternary entry. -/

public section
open Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Further
  renaming root26 → frequency
namespace FixedShore
open Legendre.Kary.Signed.Laurent.FourierNewton
open NinthRoster NinthRoster.NamedNine NinthRoster.NinthFibre NinthRoster.CyclicFibre
open Roster.Fifth.Displayed.Numbered.Examples
open Roster.Fifth.Displayed
open ThreePower.Circle.ShortWindow (point)
open RFT31.OriginalTernaryPremises.CompactLiteralRoster (compactRoster)

/-- This key also has full fibres on both shores. -/
theorem keyNine :
    fixedRow (key 9) false (point 9) (point 26) ∧
      fixedRow (key 9) true (point 9) (point 26) := by
  have range : MateRange.conclusion := allTernaryAndNinth
  have h := (range.2.2.2.2.2.1 9 (key 9) (readerRefl _)).2 _ (readerRefl _)
  exact ⟨h false _ _ ninth frequency, h true _ _ ninth frequency⟩

/-- Both shores of row 30 have finite torsion mate sets. -/
theorem thirtiethPair :
    let r := compactRoster 29
    letI : NeZero r.n := ⟨r.nonzero⟩
    (candidates (RFT31.OriginalTernaryPremises.decoded r (point 3) false)).Finite ∧
    (candidates (RFT31.OriginalTernaryPremises.decoded r (point 3) true)).Finite := by
  have named : Numbered.PrintedCompactFullClauses := namedPairsAndOrbits
  have h := named.1.1 (point 3) cubic.1 cubic.2 29
  exact ⟨h false, h true⟩

end FixedShore
