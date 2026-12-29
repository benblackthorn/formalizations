module

public import RFT41C14BoundaryChart

public section

/- The sign is attached to the two original odd bits, with the
   positive seventh wave W=−q. No Galois substitution is used. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

/-- Fourier phase from the product of the residue representatives. -/
@[expose] def wave (q : ℂ) (x y : K) : ℂ := (-q)^(x.val*y.val)

export RF.T41.Fourteen.PhysicalLength.Chirp (period)

private theorem phase_nat (hq : IsPrimitiveRoot q 14) (m n : ℕ) :
    phase q (m : Key) (n : Key) = q^(m*n) := by
  rw [phase,pow_mul,period hq,← pow_mul,Nat.mul_comm m,pow_mul,period hq,
    ← pow_mul,Nat.mul_comm]

theorem entry (hq : IsPrimitiveRoot q 14) (a b : Bool) (x y : K) :
    phase q (label a x) (label b y) = wave q x y * (-1:ℂ)^(code a*code b) := by
  have expand : (8*x.val+7*code a)*(8*y.val+7*code b) =
      8*(x.val*y.val)+7*(code a*code b) +
        14*(4*x.val*y.val+4*x.val*code b+4*code a*y.val+3*code a*code b) := by ring
  have eight : q^8 = -q := by
    rw [show 8 = 7+1 from rfl,pow_succ,Anchor.half hq,neg_one_mul]
  rw [label,label,phase_nat hq,expand,pow_add,pow_add,pow_mul q 8,
    pow_mul q 7,pow_mul q 14,hq.pow_eq_one,one_pow,mul_one,Anchor.half hq,eight]
  rfl

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
