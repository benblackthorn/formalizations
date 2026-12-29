module

public import BHT4DisplayBoard

public section

noncomputable section

namespace Butson.OrderedFive.Display

/-- Polynomial formula for the exponent in each of the four blocks. -/
@[expose] def form (x y : Slot) : Key :=
  let i := x.2
  let j := y.2
  if x.1 then
    if y.1 then 3*i^2 + j^2 - 2*i*j else 3*j^2 - i*j
  else
    if y.1 then i*j - i^2 else i*j

theorem all_cells (x y : Slot) : digit x y = form x y := by
  rcases x with ⟨b,i⟩
  rcases y with ⟨c,j⟩
  cases b <;> cases c <;> revert i j <;> decide

end Butson.OrderedFive.Display
