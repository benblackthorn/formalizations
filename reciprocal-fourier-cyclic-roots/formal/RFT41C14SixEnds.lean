module

public import RFT41C14SixRectangle

public section

/- Four profiles at (6,8) and three at (6,7) are determined without case-lookup hypotheses. At
(6,7) leave the literal 3+3 versus 5+2 rectangle, not its expected value. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

theorem wing_61 (hq : IsPrimitiveRoot q 14) :
    block q 4 2 6 1=41160 ∧ block q 3 3 6 1=48020 := by
  constructor
  · rw [(single_six hq (i:=4) (j:=2) (m:=6) (by decide) (by decide)).total
        (by decide) (by decide)]
    norm_num [value,clip_bill 4 2 (by decide),flat_bill,Nat.choose]
  · rw [(single_six hq (i:=3) (j:=3) (m:=6) (by decide) (by decide)).total
        (by decide) (by decide)]
    norm_num [value,clip_bill 3 3 (by decide),flat_bill,Nat.choose]

theorem wing_71 (hq : IsPrimitiveRoot q 14) :
    block q 4 2 7 1=5880 ∧ block q 3 3 7 1=6860 := by
  constructor
  · rw [(single_six hq (i:=4) (j:=2) (m:=7) (by decide) (by decide)).total
        (by decide) (by decide)]
    norm_num [value,clip_bill 4 2 (by decide),flat_bill,Nat.choose]
  · rw [(single_six hq (i:=3) (j:=3) (m:=7) (by decide) (by decide)).total
        (by decide) (by decide)]
    norm_num [value,clip_bill 3 3 (by decide),flat_bill,Nat.choose]

theorem wing_62 (hq : IsPrimitiveRoot q 14) : block q 3 3 6 2=10290 := by
  rw [(double_six hq).total (by decide) (by decide)]
  norm_num [value,inside_bill,flat_bill,Nat.choose]

theorem wing_43 (hq : IsPrimitiveRoot q 14) : block q 5 1 4 3=82320 := by
  rw [(outer_rect hq (b:=3) (.inl rfl)).total (by decide) (by decide)]
  norm_num [value,inside_bill,flat_bill,Nat.choose]

theorem wing_44 (hq : IsPrimitiveRoot q 14) : block q 5 1 4 4=10290 := by
  rw [(outer_rect hq (b:=4) (.inr rfl)).total (by decide) (by decide)]
  norm_num [value,inside_bill,flat_bill,Nat.choose]

theorem remainder_7 (hq : IsPrimitiveRoot q 14) :
    mixed q 6 7=171500+block q 3 3 5 2 := by
  rw [mixed_7 hq,(wing_61 hq).1,(wing_61 hq).2,wing_43 hq]
  ring

theorem complete_8 (hq : IsPrimitiveRoot q 14) :
    mixed q 6 8=33320 := by
  rw [mixed_8 hq,(wing_71 hq).1,(wing_71 hq).2,wing_62 hq,wing_44 hq]
  norm_num

end RF.T41.Fourteen.Rows.SixTally
