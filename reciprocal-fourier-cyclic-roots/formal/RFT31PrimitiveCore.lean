module

public import RFT31PrimitiveMiddle
public import RFT31PrimitiveEscape

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

theorem core14 {B : ZMod 14 → ℂ} (D : Model K ω B) (hω : IsPrimitiveRoot ω 14)
    (hb : fixedOrder B 3) (h0 : profile ω B 0 = 1) : core K ω B prim14 := by
  have hw := D.compatible hω hb
  have hz : profile ω B 0 = ((1 : ℕ) : ℂ) := h0.trans Nat.cast_one.symm
  intro k hk
  have hh : ∀ j : ZMod 14, j ∉ prim14 →
      (0 : ZMod 14).val % 2 = j.val % 2 ∨ (0 : ZMod 14).val % 7 = j.val % 7 := by decide
  rcases hh k hk with h|h
  · exact Anchor.reach (m := 2) hw (by decide : Nat.Prime 7) (by decide : 0 < 1)
      rfl (by decide) h hz (by decide)
  exact Anchor.reach (m := 7) hw Nat.prime_two (by decide : 0 < 1)
    rfl (by decide) h hz (by decide)

theorem core20 {A B : ZMod 20 → ℂ} (D : Model K ω B) (hω : IsPrimitiveRoot ω 20)
    (ha : fixedOrder A 3) (hb : fixedOrder B 3) (hm : mating A B) :
    core K ω B prim20 := by
  have hw := D.compatible hω hb
  have hz : profile ω B 0 = ((1 : ℕ) : ℂ) :=
    (zero_value_ternary hω ha hb hm).trans Nat.cast_one.symm
  have he (j : ZMod 20) (h : (0 : ZMod 20).val % 5 = j.val % 5) :
      Relation.EqvGen (edge K (profile ω B)) 0 j :=
    Anchor.reach (m := 5) hw Nat.prime_two (by decide : 0 < 2)
      rfl (by decide) h hz (by decide)
  obtain ⟨m,hm',hh⟩ := middle_three_five D hω ha hb hm rfl
  have hu : ∀ j : ZMod 20, j ∉ prim20 → (0 : ZMod 20).val % 4 = j.val % 4 ∨
      (0 : ZMod 20).val % 5 = j.val % 5 ∨ (middle 20).val % 4 = j.val % 4 := by decide
  intro j hj
  rcases hu j hj with h|h|h
  · exact Anchor.reach (m := 4) hw (by decide : Nat.Prime 5) (by decide : 0 < 1)
      rfl (by decide) h hz (by decide)
  · exact he j h
  exact Relation.EqvGen.trans _ _ _ (he (middle 20) (by decide))
    (Anchor.reach (m := 4) hw (by decide : Nat.Prime 5) (by decide : 0 < 1)
      rfl (by decide) h hm' hh)

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
