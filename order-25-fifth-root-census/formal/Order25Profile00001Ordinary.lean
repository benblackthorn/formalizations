module

public import Order25ProfileOrdinaryFibre
public import Order25ProfileRawMatrix
public import Order25Profile00001CheckedRoster
public import Order25Profile00001RawRankHistogram
public import Order25PrintedProfileCoverage
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Basic

/-! Count the ordinary classes in profile 00001. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

open ProfileData (aligned pull)
open Order25.RowIncidence.Geometry (Line normal_line read)
open Order25.RowIncidence.Geometry.CountAct.Physical (matrixAt mass_matrixAt)
open LegendrePairs.Order25.Lines.Orbit (Gamma Stable palette palette_eq mass)
open LegendrePairs.Order25.Lines.Orbit.Pointed (Stabilizer OrdinaryFibre local_average_indexed)

/-- We use the printed profile itself, not just a representative of its orbit. -/
theorem read_printed_palette (i : Fin 10) :
    read (palette (printedProfile i)) = printedProfile i := by
  funext k
  have h : ∀ j : Fin 6, lexPerm j 0 = (0 : F) ∧ lexPerm j 1 = (1 : F) := by decide
  let u : Line := ⟨printedProfile i k,h (printedInput i k)⟩
  exact congrArg (fun v : Line => v.val) (normal_line u)

/-- Stability reads the moving profile on the left of the alignment. -/
theorem printedStable_align (i : Fin 10) (g : Gamma) :
    Stable g (palette (printedProfile i)) ↔
      aligned (pull g (printedProfile i)) (printedProfile i) := by
  change palette (printedProfile i) =
    palette (pull g (read (palette (printedProfile i)))) ↔ _
  rw [read_printed_palette]
  exact eq_comm.trans (palette_eq (pull g (printedProfile i)) (printedProfile i))

theorem printedStable_iff (i : Fin 10) (g : Gamma) :
    Stable g (palette (printedProfile i)) ↔
      computedPull g (printedInput i) = printedInput i := by
  rw [printedStable_align,aligned_iff_word,computedPull_eq,← printed_input_read i,wordPull_read]

/-- The stabilizer of the five normalized permutation labels in profile 00001. -/
abbrev Actual00001 := Stabilizer (palette (printedProfile 1))

/-- Identify the stabilizer on labels with the changes preserving the profile up to alignment. -/
def sameActor00001 : Actual00001 ≃ Stable00001 :=
  Equiv.subtypeEquivRight (printedStable_align 1)

/-- Every local actor is represented once and only once by one of the sixteen
original tickets. The map to the aligned domain preserves the full actor. -/
def physicalIndex00001 : Actual00001 ≃ Fin 16 :=
  sameActor00001.trans stableTicketEquiv00001

/-- Unflatten on the same actor; matching the rank alone would not suffice. -/
theorem ticket_matrix00001 (g : Stable00001) :
    matrixAt (printedProfile 1) g.val.1 g.val.2.1.val g.val.2.2 =
      rawGauge00001 (tickets00001 (stableTicketEquiv00001 g)) := by
  let t := tickets00001 (stableTicketEquiv00001 g)
  obtain ⟨hr,ha,hb⟩ := stableTicketAddress00001 g
  have hrow : (fun s : F => t.rowMap ⟨s.val,ZMod.val_lt s⟩) = (fun s => g.val.1 s) := by
    funext s
    have e := congrFun hr ⟨s.val,ZMod.val_lt s⟩
    change t.rowMap ⟨s.val,ZMod.val_lt s⟩ = g.val.1 (s.val : F) at e
    rw [ZMod.natCast_zmod_val] at e
    exact e
  change _ = matrixAt (printedProfile 1) (fun s => t.rowMap ⟨s.val,ZMod.val_lt s⟩)
    t.scale t.shift
  change t.scale = g.val.2.1.val at ha
  change t.shift = g.val.2.2 at hb
  rw [hrow,ha,hb]

theorem actor_mass00001 (a : Actual00001) :
    mass a.val (palette (printedProfile 1)) =
      5 ^ (25 - rawRank00001 (physicalIndex00001 a)) := by
  rw [mass_matrixAt _ _ a.property,read_printed_palette]
  let g := sameActor00001 a
  change (5 : ℕ) ^ (25 - (matrixAt (printedProfile 1) g.val.1 g.val.2.1.val g.val.2.2).rank) =
    5 ^ (25 - (rawGauge00001 (tickets00001 (stableTicketEquiv00001 g))).rank)
  rw [ticket_matrix00001]

theorem indexed_mass00001 (i : Fin 16) :
    mass (physicalIndex00001.symm i).val (palette (printedProfile 1)) =
      5 ^ (25 - rawRank00001 i) := by
  rw [actor_mass00001,Equiv.apply_symm_apply]

/-- The printed 00001 profile, at all offsets, modulo ordinary equivalence only.
The stabilizer sum is proved from the sixteen actual Schur certificates. -/
theorem ordinary00001_card :
    Nat.card (OrdinaryFibre (printedProfile 1)) = 25850 := by
  have h := local_average_indexed (palette (printedProfile 1)) physicalIndex00001
  simp only [indexed_mass00001] at h
  rw [raw_codimension_power_sum00001,read_printed_palette] at h
  apply Nat.mul_left_cancel (show 0 < 16 by decide)
  exact h.symm

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
