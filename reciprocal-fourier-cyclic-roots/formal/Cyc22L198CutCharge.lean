module

public import Cyc22L198CutChoice
public import Cyc22EraseSlopeLaw

public section

namespace RF.CyclicRootRoles.At22.Literal
open scoped BigOperators Classical
open Cyc22.LengthInterface (Lines roster freqZeros Transversality)
open Cyc22.LengthInterface.Erasure.Moving (u0 radialData)
open Cyc22.LengthInterface.Erasure.Moving.Patch (Choice)
open RF.CyclicRootRoles.At22.FixChart (speed)
noncomputable section
variable {H : Weight} {k : ↥(roster zeta)} {h w a : Vec} {r : Mask}
open Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer (charge)

/- The old directional charge is the NEGATIVE of the sum on
   the actual vanishing forms. There is no independent phase change. -/
theorem signed_cut (c : Choice zeta k h w) :
    (∑ m : Mark, if selected (address k.val) m then speed c m else 0) =
      -(charge c) := by
  rw [cut_total]
  change (∑ i ∈ k.val.1, -c.μ i) + (∑ j ∈ freqZeros k.val.2, -c.ν j) =
    -((∑ i ∈ k.val.1, c.μ i) + (∑ j ∈ freqZeros k.val.2, c.ν j))
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, neg_add_rev, add_comm]

theorem regular_charge (c : Choice zeta k h w) (good : charged H) (rate : speed c = H) :
    charge c ≠ 0 := by
  have cut := signed_cut c
  rw [rate, cut_total] at cut
  intro e
  apply cut_nonzero good k
  exact cut.trans ((congrArg Neg.neg e).trans neg_zero)

theorem available (line : Lines zeta k.val.1 k.val.2 h w) {j : G}
    (hj : j ∈ freqZeros k.val.2) : u0 zeta h j ≠ 0 := by
  have hit := ((literal_lines line).2 (.inr j)).mpr hj
  rw [co_freq] at hit
  exact hit

end
end RF.CyclicRootRoles.At22.Literal
