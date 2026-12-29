module

public import RFT31PrimitiveBlock

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

/-- Three unit terms summing to zero have one common cube. -/
theorem same_cube {a b c : ℂ} (ha : mass a = 1) (hb : mass b = 1)
    (hc : mass c = 1) (h : a + b + c = 0) : a^3 = b^3 := by
  have hg := congrArg (starRingEnd ℂ) h
  rw [map_add,map_add,map_zero] at hg
  unfold mass at ha hb hc
  have he : a*b+b*c+a*c = 0 := by
    linear_combination a*b*c*hg - b*c*ha - a*c*hb - a*b*hc
  linear_combination (a-b)*(a+b)*h - (a-b)*he

theorem twist_unit (hω : IsPrimitiveRoot ω n) (k j : ZMod n)
    (hv : IsOfFinOrder (v j)) : mass (character ω k j * v j) = 1 := by
  have ht : IsOfFinOrder (character ω k j) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨n,NeZero.pos n,?_⟩
    rw [character,pow_flip _ j.val n,pow_flip ω k.val n,hω.pow_eq_one,one_pow,one_pow]
  rw [mass,map_mul,mul_mul_mul_comm,torsion_unit ht,torsion_unit hv,mul_one]

theorem twist_cancel {u w a b c d : ℂ} (hu : u ≠ 0)
    (ha : (a*u)^3 = (b*w)^3) (hc : (c*u)^3 = (d*w)^3) :
    a^3*d^3 = b^3*c^3 := by
  rw [mul_pow,mul_pow] at ha hc
  apply mul_right_cancel₀ (pow_ne_zero 3 hu)
  linear_combination d^3*ha - b^3*hc

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
