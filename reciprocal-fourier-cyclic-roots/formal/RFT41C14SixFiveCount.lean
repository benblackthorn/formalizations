module

public import RFT41C14SixFiveKey

public section

/- Three signed predicates on the five-key target, no assumed numerical totals. The unresolved
33:42 square is the actual defect sum on the original masks. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

theorem FiveKey.dyad (g : FiveKey q) (hq : IsPrimitiveRoot q 14) :
    block q 4 2 5 1=125244 := by
  rw [(gate_single hq g.first (by decide)).total (by decide) (by decide)]
  simp only [value,add_zero,clip_bill 4 2 (by decide),flat_bill,dyad_rows,pivot_51]
  norm_num [Nat.choose]

theorem FiveKey.triple (g : FiveKey q) (hq : IsPrimitiveRoot q 14) :
    block q 3 3 5 1=145236 := by
  rw [(gate_single hq g.second (by decide)).total (by decide) (by decide)]
  simp only [value,add_zero,clip_bill 3 3 (by decide),flat_bill,coset_rows,wide_51]
  norm_num [Nat.choose]

theorem FiveKey.double (g : FiveKey q) (hq : IsPrimitiveRoot q 14) :
    block q 3 3 5 2=31458 := by
  rw [(gate_double hq g.third).total (by decide) (by decide)]
  simp only [value,add_zero,inside_bill,flat_bill,coset_rows,wide_52]
  norm_num [Nat.choose]

theorem FiveKey.rectangle (g : FiveKey q) (hq : IsPrimitiveRoot q 14) :
    mixed q 6 7=202958 := by
  rw [remainder_7 hq,g.double hq]
  norm_num

end RF.T41.Fourteen.Rows.SixTally
