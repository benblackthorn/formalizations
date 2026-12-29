module

public import RFT41C14SixTieCount

public section

/- Conditional order-14 signed rank sum on actual masks. The only three additional inputs are
literal pointwise rank/deficiency tests; no aggregate, six-bin or length hypothesis. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

theorem mixed_square (hq : IsPrimitiveRoot q 14)
    (f : FiveKey q) (a : ApartRanks q) (g : SharedRanks q) :
    mixed q 6 6=669732 := by
  rw [mixed_6 hq,f.dyad hq,f.triple hq,tied_square hq a g]
  norm_num

theorem mixed_strip_six (hq : IsPrimitiveRoot q 14)
    (f : FiveKey q) (a : ApartRanks q) (g : SharedRanks q) :
    mixedStrip q 6=594272 := by
  change (∑ d ∈ Finset.range 3, weight 6 (6+d)*mixed q 6 (6+d))=_
  norm_num [Finset.sum_range_succ,weight]
  rw [mixed_square hq f a g,f.rectangle hq,complete_8 hq]
  norm_num

theorem pure_remainder (hq : IsPrimitiveRoot q 14) :
    strip q 6=66360+mixedStrip q 6 := by
  linear_combination six_mixed_remaining hq - six_remaining hq

theorem strip_six (hq : IsPrimitiveRoot q 14)
    (f : FiveKey q) (a : ApartRanks q) (g : SharedRanks q) :
    strip q 6=660632 := by
  rw [pure_remainder hq,mixed_strip_six hq f a g]
  norm_num

/-- A consumer, not a proof of its three per-mask input tests. -/
theorem labelled_of_tests (hq : IsPrimitiveRoot q 14)
    (f : FiveKey q) (a : ApartRanks q) (g : SharedRanks q) :
    labelled q= -8464344 := by
  rw [six_remaining hq,strip_six hq f a g]
  norm_num

end RF.T41.Fourteen.Rows.SixTally
