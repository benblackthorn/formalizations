module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import RFT41C14LiteralReadout

public section

/- Original coordinates only. No evaluations at a replacement root. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Anchor
open scoped BigOperators

open RF.T41.Fourteen.PhysicalLength renaming Signal → Vec

variable {q : ℂ}

theorem half (hq : IsPrimitiveRoot q 14) : q^7 = -1 := by
  have h : (q^7-1)*(q^7+1) = 0 := by
    calc
      _ = q^14-1 := by ring
      _ = 0 := by rw [hq.pow_eq_one,sub_self]
  rcases mul_eq_zero.mp h with a|a
  · exact ((show ¬(14 ∣ (7 : ℕ)) by decide)
      (hq.dvd_of_pow_eq_one 7 (sub_eq_zero.mp a))).elim
  · exact eq_neg_of_add_eq_zero_left a

end RF.T41.Fourteen.PhysicalLength.Anchor
