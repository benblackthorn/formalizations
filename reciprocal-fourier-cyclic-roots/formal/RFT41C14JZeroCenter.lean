module

public import RFT41C14GlobalTwo

public section

/- Literal CRT labels (b,i) with long input bit b and majority output bit m arbitrary. The
sparse inverse equations are at the ORIGINAL keys x,y,u,v. The minority output triple N need not
be centered. We use the Mathlib characterization card_eq_three. -/
noncomputable section
namespace RF.T41.Fourteen.Newton.JZero

/-- Sign associated to the selected parity in the single-occupancy case. -/
@[expose] def spin (b : Bool) : ℂ := if b then -1 else 1

variable {ψ : ℂ} {N : Finset I}

end RF.T41.Fourteen.Newton.JZero
