module

public import RFT31PrimitivePrice
public import RFT31PrimitiveThird
public import RFT31PrimitiveBound

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

open Diagonal

theorem middle_three_five (D : Model K ω B) (hω : IsPrimitiveRoot ω n)
    (ha : fixedOrder A 3) (hb : fixedOrder B 3) (hm : mating A B)
    (hn : n = 20) : ∃ m : ℕ, profile ω B (middle n) = (m : ℂ) ∧ ¬5 ∣ m := by
  have hd : n = n/2*2 := by omega
  obtain ⟨a,b,he⟩ := middle_price hω hd hb
  let m := (price a b).toNat
  have hv : (m : ℤ) = price a b := Int.toNat_of_nonneg (price_nonneg a b)
  have hw : profile ω B (middle n) = (m : ℂ) := by rw [he,← hv,Int.cast_natCast]
  have hk := midpoint_nonzero hd
  have hu := bounded_nat hω ha hb hm hk hw
  have h3 := ternary_mod D hω hb hk hw
  have hnz : m ≠ 0 := by
    intro hm0
    have hl : (middle n).val % 5 = 0 := by
      rw [middle,ZMod.val_natCast,hn]
    apply two_nonzero D hω hb (zero_value_ternary hω ha hb hm)
      (by decide : 0 < 2) (show n = 2^2*5 from hn) hl
    rw [hw,hm0,Nat.cast_zero]
  refine ⟨m,hw,fun hf => ?_⟩
  have ha' : (5 : ℤ) ∣ m := by exact_mod_cast hf
  rw [hv] at ha'
  have hd' := five_inert ha'
  rw [← hv] at hd'
  have hu' : 25 ∣ m := by exact_mod_cast hd'
  omega

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
