module

public import RFT31TurnAlias

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}

variable {p q b : ℕ}

theorem bad_index (D : Model K ω B) (hω : IsPrimitiveRoot ω n) (hb : fixedOrder B 3)
    (hp : p.Prime) (hq : q.Prime) (hb' : 0 < b) (hn : n = q ^ b * p)
    (hpq : ¬p ∣ q^b) (hqp : ¬q ∣ p) (h0 : profile ω B 0 = 1)
    (hbad : ¬connected K (profile ω B)) :
    ∃ k : ZMod n, residue p k ≠ 0 ∧ silent q (readW D k) := by
  let : Fact p.Prime := ⟨hp⟩
  have hw := D.compatible hω hb
  have hz : profile ω B 0 = ((1 : ℕ) : ℂ) := h0.trans Nat.cast_one.symm
  by_contra h
  apply hbad
  apply Anchor.by_origin
  intro k
  by_cases hk : residue p k = 0
  · have he : residue p (0 : ZMod n) = residue p k := by
      rw [hk,residue,ZMod.val_zero,Nat.cast_zero]
    exact Anchor.reach hw hq hb' hn hqp (agree he) hz hq.not_dvd_one
  obtain ⟨l,hl,hlk⟩ := bridge hp hn hpq k
  have he : Relation.EqvGen (edge K (profile ω B)) 0 l :=
    Anchor.reach hw hp (by decide : 0 < 1)
      (show n = p^1 * q^b by rw [pow_one,mul_comm]; exact hn) hpq
      (by rw [ZMod.val_zero, Nat.zero_mod,hl]) hz hp.not_dvd_one
  by_contra hfail
  have hno : ¬Relation.EqvGen (edge K (profile ω B)) k l :=
    fun hu => hfail (Relation.EqvGen.trans _ _ _ he (Relation.EqvGen.symm _ _ hu))
  exact h ⟨k,hk,nonedge D hω hb hq hb' hn hqp (agree hlk.symm) hno⟩

theorem spectral_failure (D : Model K ω B) (hm : motions K (3*n))
    (hω : IsPrimitiveRoot ω n) (hb : fixedOrder B 3)
    (hp : p.Prime) (hq : q.Prime) (hb' : 0 < b) (hn : n = q ^ b * p)
    (hpq : ¬p ∣ 3*q^b) (hqp : ¬q ∣ p) (h0 : profile ω B 0 = 1)
    (hbad : ¬connected K (profile ω B)) :
    ∀ l : ZMod n, residue p l ≠ 0 → silent q (readW D l) := by
  let : Fact p.Prime := ⟨hp⟩
  have hpq' : ¬p ∣ q^b := fun h => hpq (dvd_mul_of_dvd_right h _)
  obtain ⟨k,hk,hs⟩ := bad_index D hω hb hp hq hb' hn hpq' hqp h0 hbad
  intro l hl P hi hP
  obtain ⟨a,ha,hc,he⟩ := choose_turn hp hn hpq hk hl
  have ht := turn_silent D hm hω hb hs a ha hc P hi hP
  apply (Ideal.Quotient.eq_zero_iff_mem (I := P)).mp
  rw [← alias_eq D hω hb hq hb' hn (agree he) P hi hP]
  exact (Ideal.Quotient.eq_zero_iff_mem (I := P)).mpr ht

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
