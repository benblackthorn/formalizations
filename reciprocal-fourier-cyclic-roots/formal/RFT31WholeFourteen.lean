module

public import RFT31WholeOdd
public import RFT31PrimitiveProper

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

theorem impossible14 {B x v : ZMod 14 → ℂ}
    (H : Excursion ω B x v prim14) (hω : IsPrimitiveRoot ω 14)
    (ht : tones ω v = prim14) (hw : profile ω B 7 ≠ 0) : False := by
  obtain ⟨z,hz⟩ := H.zero_difference (H.anti hω rfl (by decide))
  have he := H.odd (Q := {7}) hω rfl ht (by decide) z
  rw [hz,mul_zero,Finset.sum_singleton] at he
  have hs := (mul_eq_zero.mp he.symm).resolve_left (by norm_num)
  apply hw
  rw [← H.ray_power hω z 7,hs,mass,zero_mul]

theorem order14 : atLength 14 := by
  intro A B ha hb hm
  obtain ⟨ω,hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 14 :=
    ⟨_,Complex.isPrimitiveRoot_exp 14 (by decide)⟩
  obtain ⟨K,hK⟩ := build_field (3*14)
  obtain ⟨D⟩ := model hK hω hb
  have h0 := zero_value_ternary hω ha hb hm
  apply at_of_stable D hω ha hb hm (core14 D hω hb h0)
  intro x v H
  exact impossible14 H hω (total14 H D hω ha hb hm)
    (two_nonzero D hω hb h0 (by decide : 0 < 1) (show 14 = 2^1*7 from rfl) (by decide))

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
