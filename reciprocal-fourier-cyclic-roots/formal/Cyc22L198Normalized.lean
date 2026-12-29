module

public import Cyc22L198Contraction

public section

/- Exact comparison with the s-power-torsion quotient of After.
   This does not replace that quotient with After by assumption. -/
namespace RF.CyclicRootRoles.At22.FixChart
open scoped BigOperators Classical
open Cyc22.LengthInterface (roster wave)
open Cyc22.LengthInterface.Erasure.Moving (fwd dual phase away Closure toClosure)
open Cyc22.LengthInterface.Erasure.Moving.Patch
  (Choice Row Poly varAt equation relationIdeal intoBefore rho After intoAfter base)
noncomputable section
variable {k : ↥(roster zeta)} {h w : G → ℂ} (c : Choice zeta k h w)

/-- Saturated graph ideal at the selected position and coordinate mark. -/
abbrev J := graphClosure (speed c) c.L (.inl c.I)

end
end RF.CyclicRootRoles.At22.FixChart
