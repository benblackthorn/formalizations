module

public import RFT31AnchorClique

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed.Anchor

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {w x : ZMod n → ℂ} {ω : ℂ}

omit [NeZero n] in
/-- Each parity class is joined by a place over p. The only bridge needed
is from frequency 0 to frequency p at a place over two. -/
theorem two_prime (hw : compatible K w) {p : ℕ} (hp : p.Prime) (ho : p % 2 = 1)
    (hn : n = 2 * p) (ha : anchors w p) : connected K w := by
  obtain ⟨A, B, h0, h1, hu, hv, ht⟩ := ha
  have hpn : n = p ^ 1 * 2 := by rw [pow_one, mul_comm]; exact hn
  have h2n : n = 2 ^ 1 * p := by rw [pow_one]; exact hn
  have hp2 : ¬p ∣ 2 := by
    intro hd
    have h := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hp.two_le
    omega
  have h2p : ¬2 ∣ p := by rw [Nat.dvd_iff_mod_eq_zero, ho]; decide
  have hval : (p : ZMod n).val = p :=
    ZMod.val_natCast_of_lt (by have := hp.pos; omega)
  have hb : Relation.EqvGen (edge K w) 0 (p : ZMod n) :=
    reach hw Nat.prime_two (by decide : 0 < 1) h2n h2p
      (by rw [ZMod.val_zero, hval, Nat.mod_self, Nat.zero_mod]) h0 ht
  apply by_origin
  intro k
  by_cases he : k.val % 2 = 0
  · exact reach hw hp (by decide : 0 < 1) hpn hp2
      (by rw [ZMod.val_zero, he]) h0 hu
  · have hodd : k.val % 2 = 1 := by omega
    apply Relation.EqvGen.trans _ _ _ hb
    exact reach hw hp (by decide : 0 < 1) hpn hp2
      (by rw [hval, ho, hodd]) h1 hv

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed.Anchor
