module

public import Order25PrintedFibresCompatibility
public import Order25Profile00000Ordinary
public import Order25Profile00001Ordinary
public import Order25Profile00011AllChecked
public import Order25Profile00012AllChecked
public import Order25Profile00112AllChecked
public import Order25Profile00121AllChecked
public import Order25Profile00123AllChecked
public import Order25Profile00124Ticket00
public import Order25Profile01234AllChecked
public import Order25Profile01254AllChecked
import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.Cardinal.Finite

/-! Recover the ordinary row-class count by summing the ten profile fibres. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

open LegendrePairs.Order25.Lines.Orbit (Classes)
open LegendrePairs.Order25.Lines.Orbit.Pointed (OrdinaryFibre)
open ProfileData (Offsets)

/-- The ten ordinary class counts in the order of the profile table. -/
@[expose] def printedOrdinaryCounts : Fin 10 → ℕ :=
  ![5536,25850,12250,39375,39375,20375,39375,78125,19700,4080]

theorem printed_ordinary_count_at (i : Fin 10) :
    Nat.card (OrdinaryFibre (printedProfile i)) = printedOrdinaryCounts i := by
  fin_cases i
  · exact ordinary00000_card
  · exact ordinary00001_card
  · exact ordinary00011_card
  · exact ordinary00012_card
  · exact ordinary00112_card
  · exact ordinary00121_card
  · exact ordinary00123_card
  · exact ordinary00124_raw_ticket_card
  · exact ordinary01234_card
  · exact ordinary01254_card

private instance (i : Fin 10) : Finite (OrdinaryFibre (printedProfile i)) :=
  Finite.of_surjective (Quot.mk _ : Offsets → OrdinaryFibre (printedProfile i))
    (fun x => Quot.exists_rep x)

/-- Count the ordinary row classes by summing the printed profile fibres. -/
theorem row_card_from_printed_fibres : Nat.card Classes = 284041 := by
  rw [← printedFibres_same_card, Nat.card_sigma]
  simp only [printed_ordinary_count_at]
  decide

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
