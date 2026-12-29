module

public import RFT31PrimitiveCap
public import RFT31PrimitiveSpurious
public import RFT31PrimitiveSplit
import Mathlib.Data.Finset.Card

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

omit [NeZero n] in
theorem remaining {P T : Finset (ZMod n)} (ht : T ⊆ P) (hne : T ≠ P) :
    T.card < P.card := lt_of_not_ge fun h => hne (Finset.eq_of_subset_of_card_le ht h)

theorem six14 {A B x v : ZMod 14 → ℂ}
    (H : Excursion ω B x v prim14) (D : Model K ω B) (hω : IsPrimitiveRoot ω 14)
    (ha : fixedOrder A 3) (hb : fixedOrder B 3) (hm : mating A B)
    (h : tones ω v ≠ prim14) : (select14.filter fun j => v j ≠ 0).card = 3 := by
  have hp := Finset.card_pos.mpr H.inhabited
  have hc := H.cap hω ha hb hm (by decide)
  have ht := H.three D hω hb (by decide) (by decide)
  have he := remaining H.confined h
  rw [show prim14.card = 6 by decide] at he
  have hh := paired_count one14 rfl (H.anti hω rfl (by decide))
  omega

theorem six20 {A B x v : ZMod 20 → ℂ}
    (H : Excursion ω B x v prim20) (D : Model K ω B) (hr : motions K (3*20))
    (hω : IsPrimitiveRoot ω 20) (ha : fixedOrder A 3) (hb : fixedOrder B 3)
    (hm : mating A B) (h : tones ω v ≠ prim20) :
    (select20.filter fun j => v j ≠ 0).card = 3 := by
  have hp := Finset.card_pos.mpr H.inhabited
  have hc := H.cap hω ha hb hm (by decide)
  have ht := H.three D hω hb (by decide) (by decide)
  have he := remaining H.confined h
  rw [show prim20.card = 8 by decide] at he
  have hh := paired_count one20 rfl (H.anti hω rfl (by decide))
  by_contra hne
  exact H.not_twelve D hr hω hb (by omega) (by omega)

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
