module

public import RFT41C14Pair
public import RFT41C14AnchorFourier

public section

/- Character labels remain in the original ZMod 14. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Chirp
open scoped BigOperators

export RF.T41.Fourteen.Newton (phase)
variable {q : ℂ}

theorem period (hq : IsPrimitiveRoot q 14) (m : ℕ) : q^(m : Key).val = q^m := by
  rw [ZMod.val_natCast]
  calc
    _ = q^(m%14+14*(m/14)) := by
      rw [pow_add,pow_mul,hq.pow_eq_one,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

end RF.T41.Fourteen.PhysicalLength.Chirp
