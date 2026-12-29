module

public import RFT31PrimitiveCore
public import RFT31PrimitiveSix
public import RFT31PrimitivePigeonhole

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

theorem total14 {A B x v : ZMod 14 → ℂ}
    (H : Excursion ω B x v prim14) (D : Model K ω B) (hω : IsPrimitiveRoot ω 14)
    (ha : fixedOrder A 3) (hb : fixedOrder B 3) (hm : mating A B) : tones ω v = prim14 := by
  by_contra h
  exact h (no_proper (p := 7) (r := 7) H hω rfl one14 (by decide)
    (six14 H D hω ha hb hm h) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide))

theorem total20 {A B x v : ZMod 20 → ℂ}
    (H : Excursion ω B x v prim20) (D : Model K ω B) (hr : motions K (3*20))
    (hω : IsPrimitiveRoot ω 20) (ha : fixedOrder A 3) (hb : fixedOrder B 3)
    (hm : mating A B) : tones ω v = prim20 := by
  by_contra h
  exact h (no_proper (p := 5) (r := 5) H hω rfl one20 (by decide)
    (six20 H D hr hω ha hb hm h) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide))

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
