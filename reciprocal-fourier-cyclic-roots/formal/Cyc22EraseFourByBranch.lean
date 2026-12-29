module

public import Cyc22EraseSquareFourPayment

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open scoped BigOperators Classical

/-- Wall-four pairs with a prescribed assignment. -/
abbrev Fiber (q : ℂ) (live : Bool) (u v : Fin 5) :=
  {p : ↥(original q live) // assignment p.val = (u.val, v.val)}

variable {q : ℂ} {live : Bool}

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
end
