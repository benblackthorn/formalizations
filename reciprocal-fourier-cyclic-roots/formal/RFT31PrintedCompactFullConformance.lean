module

public import RFT31PrintedCompactFullStatement
import RFT31PrintedCompactConformance
import RFT31CompactLiteralEquivalence
import RFT31Literal26PrintedBinding
import RFT31PrintedOrdinalActualPoints
import RFT31PrintedUnmarkedProof
import RFT31MotionResult
import RFT31Mod60Phase
import RFT31SignedActionFrames

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

open NinthRoster NinthRoster.LaurentImages
open Action TorsionPoint
open RFT31.OriginalTernaryPremises.LiteralRoster
  (roster_is26_iff literal26_original_shores)
open RFT31.OriginalTernaryPremises.CompactLiteralRoster (compact_roster_eq)

private theorem original_marked_point {ζ ω : ℂ}
    (hζ : IsPrimitiveRoot ζ 60) (hω : IsPrimitiveRoot ω 26)
    (i : Fin 29) (hi : i = 16 ∨ i = 17 ∨ i = 25 ∨ i = 26) :
    ∀ X, inOrbit (supplied (originalDisplay ζ) (.inl i)) X →
      torsionPair X → schemes ω X := by
  rcases hi with rfl | rfl | rfl | rfl
  · exact printed_four_ordinal_actual_points hζ hω 16 0 (Or.inl ⟨rfl, rfl⟩)
  · exact printed_four_ordinal_actual_points hζ hω 17 8 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact printed_four_ordinal_actual_points hζ hω 25 7
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · exact printed_four_ordinal_actual_points hζ hω 26 10
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

private theorem original_parameter_point {ζ ω t : ℂ}
    (hζ : IsPrimitiveRoot ζ 60) (hω : IsPrimitiveRoot ω 26)
    (i : Fin 29) (ht : IsOfFinOrder t) :
    let F := supplied (originalDisplay ζ) (.inl i)
    inOrbit F (F t) ∧ torsionPair (F t) := by
  let F := supplied (originalDisplay ζ) (.inl i)
  have hn := Complex.norm_eq_one_of_pow_eq_one (pow_orderOf_eq_one t) ht.orderOf_pos.ne'
  have he : torsionEnds (F t) := ((actualStart i (Mod60.third hζ) hω).1 t ht).1
  refine ⟨⟨t, hn, plainFrame, ?_⟩, ?_⟩
  · exact (plainView (fun b => (he b).1)).symm
  · exact fun b j => (he b).2.1 j

/-- The listed result, with exact literal physical shores and original marked inputs. -/
theorem printed_compact_full_conforms :
    PrintedCompactClauses ∧ CompactPhysical26Clauses ∧
      CompactMarkedOrdinalClauses ∧ CompactOriginalRosterClauses := by
  refine ⟨printed_compact_conforms, ?_, ?_, ?_⟩
  · let P (R : Fin 155 → RFT31.OriginalTernaryPremises.Row) : Prop :=
      (∀ i : Fin 155, (R i).n = 26 ↔ 29 ≤ i.val ∧ i.val < 61) ∧
        ∀ (k : Fin 32) (ξ : ℂ), ξ ^ 3 = 1 → ξ ≠ 1 →
          let r := R (Fin.castAdd 94 (Fin.natAdd 29 k))
          ∃ hn : r.n = 26,
            let X : Point := fun b j =>
                RFT31.OriginalTernaryPremises.decoded r ξ b (cast (congrArg ZMod hn.symm) j)
            fixedRows X ∧ (k.val ≠ 9 → ∀ ω : ℂ, IsPrimitiveRoot ω 26 → schemes ω X)
    apply (congrArg P compact_roster_eq).mpr
    refine ⟨roster_is26_iff, ?_⟩
    intro k ξ hc hu
    exact literal26_original_shores k ξ hc hu
  · intro ζ ω hζ hω i hi
    have hs := original_marked_point hζ hω i hi
    refine ⟨?_, hs⟩
    intro t ht
    have hp := original_parameter_point hζ hω i ht
    exact hs _ hp.1 hp.2
  · exact fun ζ hζ => original_roster hζ

/-- Exact binding of the complete native result to the proof-free printed statement. -/
theorem printed_compact_full_exact_conformance : PrintedCompactFullClauses :=
  printed_compact_full_conforms

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered
