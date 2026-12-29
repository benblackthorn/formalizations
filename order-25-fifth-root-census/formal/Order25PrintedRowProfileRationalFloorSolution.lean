module

public import Order25PrintedRowProfileRationalFloorStatement
import Order25GapPairGeneralRank
import Order25GapPairLiteralSolution
import Mathlib.Logic.Equiv.Basic

/-! Establish the lower bound for rational defect and test the proposed increase to 17. -/

public section

namespace LegendrePairs.Order25.FifthCensus.GapData

open GapPair.Projected.General (letter digit_at rational_floor)

private theorem original_floor_letter (P : ProfileData.Directions) (T : PhaseTable) :
    letter P T = ProfileData.entry P (fun s k => T (s,k)) := by
  funext i j
  rw [digit_at, ProfileData.entry, mul_comm (j.2) (P j.1 i.1)]
  exact add_right_comm _ _ _

theorem printed_row_profile_rational_floor_native
    (P : ProfileData.Directions) (T : PhaseTable) :
    16 ≤ defect ℚ (ProfileData.entry P (fun s k => T (s,k))) := by
  simpa only [original_floor_letter] using! rational_floor P T

theorem printedRowProfileRationalFloor : printedRowProfileRationalFloorClaim :=
  printed_row_profile_rational_floor_native

private def exceptionalDirection : ProfileData.Directions :=
  fun k => if k = 4 then Equiv.swap (3 : F) 4 else Equiv.refl F

private def exceptionalOffset : PhaseTable :=
  fun p => if p.2 = 2 then p.1 - p.1 ^ 3 else
    if p.2 = 3 then 2 * p.1 ^ 3 + 2 * p.1 ^ 2 + p.1 else 0

private theorem exceptional_label :
    ∀ k s, exceptionalDirection k s = specialLabel s k := by decide

private theorem exceptional_witness_read :
    ProfileData.entry exceptionalDirection (fun s k => exceptionalOffset (s,k)) =
      witness := by
  funext i j
  simp only [ProfileData.entry, witness, chart, exceptional_label, exceptionalOffset]

private theorem exceptional_mate_read :
    ProfileData.entry exceptionalDirection (fun _ _ => 0) = mate := by
  funext i j
  simp only [ProfileData.entry, mate, chart, exceptional_label, Pi.zero_apply]

/-- Closed original phase witness and a separate conformance instance on its mate. -/
theorem printedRowProfileRationalFloorLiteral :
    16 ≤ defect ℚ witness ∧ defect ℚ witness = 16 ∧ 16 ≤ defect ℚ mate := by
  have a := printed_row_profile_rational_floor_native exceptionalDirection exceptionalOffset
  have b := printedRowProfileRationalFloor exceptionalDirection (0 : PhaseTable)
  change 16 ≤ defect ℚ (ProfileData.entry exceptionalDirection (fun _ _ => 0)) at b
  obtain ⟨_,_,_,_,_,_,w,_,_⟩ := GapSolution.offFourierGap
  exact ⟨by simpa only [exceptional_witness_read] using a, w,
    by simpa only [exceptional_mate_read] using b⟩

theorem row_profile_rational_floor_17_refuted :
    ¬ (∀ (P : ProfileData.Directions) (T : PhaseTable),
      17 ≤ defect ℚ (ProfileData.entry P (fun s k => T (s,k)))) := by
  intro h
  have a := h exceptionalDirection exceptionalOffset
  rw [exceptional_witness_read, printedRowProfileRationalFloorLiteral.2.1] at a
  exact (by decide : ¬ 17 ≤ (16 : ℕ)) a

end LegendrePairs.Order25.FifthCensus.GapData

end
