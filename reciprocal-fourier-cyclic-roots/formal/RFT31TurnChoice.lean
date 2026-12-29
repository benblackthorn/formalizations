module

public import RFT31TurnClasses

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}

variable {p g : ℕ} {k l : ZMod n}

/-- Chinese remaindering fixes both the ternary letters and the g-part.
The two desired classes only have to be nonzero modulo p. -/
theorem choose_turn (hp : p.Prime) (hn : n = g*p) (hg : ¬p ∣ 3*g)
    (hk : residue p k ≠ 0) (hl : residue p l ≠ 0) :
    ∃ a : ℕ, a.Coprime (3*n) ∧ a % 3 = 1 ∧ residue p ((a : ZMod n)*k) = residue p l := by
  let : Fact p.Prime := ⟨hp⟩
  let M := 3*g
  let t := residue p l / residue p k
  let b := (t-1)/(M : ZMod p)
  let a := 1 + M*b.val
  have hm : (M : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff M p).mp hg
  have ha : (a : ZMod p) = t := by
    rw [show a = 1 + M*b.val from rfl,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
      ZMod.natCast_zmod_val,show (M : ZMod p)*b = t-1 from mul_div_cancel₀ _ hm]
    ring
  have hc : a.Coprime M := (Nat.coprime_add_mul_left_left 1 M b.val).mpr (by simp)
  have hd : a.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro he
    have hs := (ZMod.natCast_eq_zero_iff _ _).mpr he
    rw [ha] at hs
    exact (div_ne_zero hl hk) hs
  refine ⟨a,?_,?_,?_⟩
  · rw [hn,← Nat.mul_assoc]
    exact Nat.coprime_mul_iff_right.mpr ⟨hc,hd⟩
  · unfold a M
    have hz : 3 * (g*b.val) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp ⟨_,rfl⟩
    rw [Nat.mul_assoc,Nat.add_mod,hz]
  · rw [residue_mul (show p ∣ n from ⟨g,hn.trans (Nat.mul_comm _ _)⟩),ha]
    exact div_mul_cancel₀ _ hk

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
