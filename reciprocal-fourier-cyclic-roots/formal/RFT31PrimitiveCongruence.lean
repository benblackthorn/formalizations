module

public import RFT31PrimitiveTriangle
public import RFT31TurnClasses
import Mathlib.Data.Nat.ModEq

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

variable {p : ℕ} {i j k r : ZMod n}

theorem twist_same_residue (hω : IsPrimitiveRoot ω n)
    (hp : p.Prime) (hd : p ∣ n) (h3 : ¬p ∣ 3) (hr : residue p r = 0)
    (hk : residue p k ≠ 0)
    (h : character ω k i ^ 3 * character ω r j ^ 3 =
      character ω k j ^ 3 * character ω r i ^ 3) : i.val % p = j.val % p := by
  let : Fact p.Prime := ⟨hp⟩
  have hm : k.val*i.val*3 + r.val*j.val*3 ≡
      k.val*j.val*3 + r.val*i.val*3 [MOD n] := by
    apply hω.pow_inj (Nat.mod_lt _ (NeZero.pos n)) (Nat.mod_lt _ (NeZero.pos n))
    rw [periodic hω.pow_eq_one,periodic hω.pow_eq_one,pow_add,pow_add]
    simpa only [character,← pow_mul] using h
  have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hm.of_dvd hd)
  have hz : (3 : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff _ _).mp h3
  unfold residue at hr hk
  simp only [Nat.cast_add,Nat.cast_mul,hr,zero_mul,add_zero,Nat.cast_ofNat] at hc
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp (mul_left_cancel₀ hk (mul_right_cancel₀ hz hc))

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
