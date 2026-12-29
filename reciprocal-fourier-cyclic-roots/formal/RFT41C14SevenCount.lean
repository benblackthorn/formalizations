module

public import RFT41C14SevenMidCount

public section

/- Price the width-seven strip in the original signed sum. The last theorem leaves width six as
its actual mixed sum, not a hypothesis asserting that sum has a prescribed value. -/
noncomputable section
namespace RF.T41.Fourteen.Rows
open Seven

theorem midpoint_weight : weight 7 7=1 := by
  norm_num [weight]

theorem last_mixed (q : ℂ) : mixedStrip q 7=mixed q 7 7 := by
  change (∑ d ∈ Finset.range 1, weight 7 (7+d)*mixed q 7 (7+d))=_
  norm_num [Finset.sum_range_succ,midpoint_weight]

theorem mixed_strip_seven {q : ℂ} (hq : IsPrimitiveRoot q 14) :
    mixedStrip q 7=951776 := by
  rw [last_mixed,mixed_identity hq,single_count hq,mid_count hq]
  norm_num

theorem strip_seven {q : ℂ} (hq : IsPrimitiveRoot q 14) : strip q 7=973952 := by
  rw [separate_strip hq 7 (by decide) (by decide),pure_seven,mixed_strip_seven hq]
  norm_num

theorem six_remaining {q : ℂ} (hq : IsPrimitiveRoot q 14) :
    labelled q = -9124976 + strip q 6 := by
  rw [through_five hq,strip_seven hq]
  ring

theorem six_mixed_remaining {q : ℂ} (hq : IsPrimitiveRoot q 14) :
    labelled q = -9058616 + mixedStrip q 6 := by
  rw [mixed_after_five hq,mixed_strip_seven hq]
  ring

end RF.T41.Fourteen.Rows
