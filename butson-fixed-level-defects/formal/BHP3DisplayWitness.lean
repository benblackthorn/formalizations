module

public import BHP3DisplayStatement
import BHP3DisplaySolution

noncomputable section

namespace BHP3Printed.Witness
open Butson.OrderedFive.Display (Slot board)
open Butson.SheetMeasure.CurveRows (defects)

public theorem height_two :
    BH board 5 ∧ BH square 5 ∧
    IsLeast (levels board) 5 ∧ IsLeast (levels square) 5 ∧
    defects board (false,0) = (0,0) ∧
    defects square ((false,0),(false,0)) = (419,259) ∧
    Fintype.card Slot = 10 ∧ Fintype.card (Slot × Slot) = 100 := by
  obtain ⟨base, raised, _, _, n₂, n₁, seedBH, squareBH⟩ :=
    BHP3Printed.physical
  have h := BHP3Printed.solution
  unfold statement at h
  exact ⟨seedBH, squareBH, h.2.2.1, h.2.2.2.1, base, raised, n₁, n₂⟩

end BHP3Printed.Witness
