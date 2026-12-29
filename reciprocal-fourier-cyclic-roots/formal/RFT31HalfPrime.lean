module

import RFT31CircleOrder
public import RFT31HalfParity
public import RFT31ShortIndicator

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {S : Finset Label} {u ω t c : ℂ} {r d p : ℕ}
variable {v : ℕ → ℂ} {x : Label → ℂ} {k h : Label}

theorem labels (k : Label) : 13 ∣ k.val ↔ k = 0 ∨ k = 13 := by
  revert k
  decide

theorem surviving (hw : IsPrimitiveRoot ω 26) (hk : ¬(k = 0 ∨ k = 13)) (h : Label) :
    (character ω k h)^30 = 1 ↔ h = 0 ∨ h = 13 := by
  rw [character, ← pow_mul ω k.val h.val, ← pow_mul ω (k.val*h.val) 30,
    hw.pow_eq_one_iff_dvd]
  have hp : Nat.Prime 13 := by decide
  constructor
  · intro hd
    have hl := dvd_trans (by decide : 13 ∣ 26) hd
    have hc := (hp.dvd_mul.mp hl).resolve_right (by decide : ¬13 ∣ 30)
    exact (labels h).mp ((hp.dvd_mul.mp hc).resolve_left (mt (labels k).mp hk))
  · rintro (rfl | rfl)
    · simp
    · rw [show (13 : Label).val = 13 by decide]
      exact ⟨k.val*15, by ring⟩

theorem rotate (ω : ℂ) (k h : Label) (j : ℕ) :
    character (ω ^ expn j) k h = character ω k h * ((character ω k h)^30)^j := by
  rw [character, character, pow_flip ω (expn j), pow_flip _ (expn j),
    expn, pow_add, pow_one, pow_mul]

theorem rotate_sum (hw : IsPrimitiveRoot ω 26) (hk : ¬(k = 0 ∨ k = 13)) (h : Label) :
    (∑ j ∈ Finset.range 13, character (ω ^ expn j) k h) =
    (if h = 0 then 13 else 0) + (if h = 13 then 13 * parity k else 0) := by
  let q := (character ω k h)^30
  have hq : q^13 = 1 := by
    have hb : character ω k h ^ 26 = 1 := by
      rw [character, pow_flip _ h.val, pow_flip ω k.val, hw.pow_eq_one, one_pow, one_pow]
    unfold q
    rw [← pow_mul]
    exact enlarged hb (by decide)
  have hg := ShortRelation.geometric (by decide : 0 < 13) hq (one_pow 13)
  have hc : q = 1 ↔ h = 0 ∨ h = 13 := surviving hw hk h
  simp only [div_one, Nat.cast_ofNat, hc] at hg
  simp only [rotate, ← Finset.mul_sum]
  rw [hg]
  by_cases h0 : h = 0
  · subst h
    simp [character, show (0 : Label) ≠ 13 by decide]
  by_cases h1 : h = 13
  · subst h
    simp [h0, split_character hw, mul_comm]
  simp [h0, h1]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
