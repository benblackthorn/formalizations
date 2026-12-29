module

public import RFT31WholeShift
public import RFT31WholePrice
public import RFT31WholeDivide
public import RFT31PrimitiveProper

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {K : Subfield ℂ} {ω : ℂ}

theorem impossible20 {A B x v : ZMod 20 → ℂ}
    (H : Excursion ω B x v prim20) (D : Model K ω B) (hω : IsPrimitiveRoot ω 20)
    (ha : fixedOrder A 3) (hb : fixedOrder B 3) (hm : mating A B)
    (ht : tones ω v = prim20) : False := by
  obtain ⟨z,hz⟩ := opposite_rays H hω ht
  obtain ⟨m,hm'⟩ := quarter_price hω hb (equal_rays H hω hz)
  have hd := integral_square (H.integral_difference (z-1))
    (hm'.symm.trans (odd_price H hω ht hz))
  have hne : (5 : ZMod 20) ≠ 0 := by decide
  have h3 := ternary_mod D hω hb hne hm'
  have hh := bounded_nat hω ha hb hm hne hm'
  have hn : m ≠ 0 := by
    intro h
    apply two_nonzero D hω hb (zero_value_ternary hω ha hb hm)
      (by decide : 0 < 2) (show 20 = 2^2*5 from rfl) (k := 5) (by decide)
    rw [hm',h,Nat.cast_zero]
  omega

theorem order20 : atLength 20 := by
  intro A B ha hb hm
  obtain ⟨ω,hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 20 :=
    ⟨_,Complex.isPrimitiveRoot_exp 20 (by decide)⟩
  obtain ⟨K,hK⟩ := build_field (3*20)
  obtain ⟨D⟩ := model hK hω hb
  apply at_of_stable D hω ha hb hm (core20 D hω ha hb hm)
  intro x v H
  exact impossible20 H D hω ha hb hm (total20 H D hK hω ha hb hm)

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
