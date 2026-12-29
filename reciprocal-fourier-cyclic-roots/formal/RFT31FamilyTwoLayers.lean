module

public import RFT31AnchorClique

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.GraphFamily

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {a s : ℕ} {ω : ℂ} {v x w : ZMod n → ℂ}
variable {K : Subfield ℂ}

omit [NeZero n] in
/-- Congruence modulo 2 uses the whole p-part; at two the bridge
connects the labels 0 and p^b, not 0 and p. -/
theorem two_layers (hw : Anchor.compatible K w) {p b A B : ℕ}
    (hp : p.Prime) (ho : p % 2 = 1) (hb : 0 < b) (hn : n = 2 * p ^ b)
    (h0 : w 0 = (A : ℂ)) (h1 : w ((p ^ b : ℕ) : ZMod n) = (B : ℂ))
    (hu : ¬p ∣ A) (hv : ¬p ∣ B) (ht : ¬2 ∣ A) : connected K w := by
  have hpn : n = p ^ b * 2 := hn.trans (Nat.mul_comm _ _)
  have h2n : n = 2 ^ 1 * p ^ b := by rw [pow_one]; exact hn
  have hp2 : ¬p ∣ 2 := by
    intro hd
    have h := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hp.two_le
    omega
  have hodd : p ^ b % 2 = 1 := by rw [Nat.pow_mod, ho, one_pow]; decide
  have h2p : ¬2 ∣ p ^ b := by rw [Nat.dvd_iff_mod_eq_zero, hodd]; decide
  have hval : ((p ^ b : ℕ) : ZMod n).val = p ^ b :=
    ZMod.val_natCast_of_lt (by have := pow_pos hp.pos b; omega)
  have hbridge : Relation.EqvGen (edge K w) 0 ((p ^ b : ℕ) : ZMod n) :=
    Anchor.reach hw Nat.prime_two (by decide : 0 < 1) h2n h2p
      (by rw [ZMod.val_zero, hval, Nat.mod_self, Nat.zero_mod]) h0 ht
  apply Anchor.by_origin
  intro k
  by_cases he : k.val % 2 = 0
  · exact Anchor.reach hw hp hb hpn hp2 (by rw [ZMod.val_zero, he]) h0 hu
  · have hh : k.val % 2 = 1 := by omega
    apply Relation.EqvGen.trans _ _ _ hbridge
    exact Anchor.reach hw hp hb hpn hp2 (by rw [hval, hodd, hh]) h1 hv

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.GraphFamily
