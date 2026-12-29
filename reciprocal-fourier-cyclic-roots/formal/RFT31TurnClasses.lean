module

public import RFT31TurnStatement
public import Mathlib.Algebra.Field.ZMod

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}

variable {p g : ℕ} {k l : ZMod n}

/-- Canonical representative of the time index reduced modulo the given modulus. -/
abbrev residue (p : ℕ) (k : ZMod n) := (k.val : ZMod p)

omit [NeZero n] in
theorem agree (he : residue p k = residue p l) :
    k.val % p = l.val % p := by
  have h := congrArg ZMod.val he
  simpa only [residue,ZMod.val_natCast] using h

theorem residue_of_cast (hd : p ∣ n) (a : ℕ) :
    residue p (a : ZMod n) = (a : ZMod p) := by
  rw [residue,ZMod.natCast_val,ZMod.cast_natCast hd]

theorem residue_mul (hd : p ∣ n) (a : ℕ) :
    residue p ((a : ZMod n)*k) = (a : ZMod p) * residue p k := by
  have he : ((a : ZMod n) * k) = ((a*k.val : ℕ) : ZMod n) := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val]
  rw [he,residue_of_cast hd,Nat.cast_mul]

theorem bridge (hp : p.Prime) (hn : n = g*p) (hg : ¬p ∣ g) (k : ZMod n) :
    ∃ l : ZMod n, l.val % g = 0 ∧ residue p l = residue p k := by
  let : Fact p.Prime := ⟨hp⟩
  let u := residue p k / (g : ZMod p)
  have hz : (g : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff g p).mp hg
  have hdn : p ∣ n := ⟨g,hn.trans (Nat.mul_comm g p)⟩
  have hl : g*u.val < n := by
    rw [hn]
    exact Nat.mul_lt_mul_of_pos_left u.val_lt
      (Nat.pos_of_ne_zero (fun h => hg (h.symm ▸ dvd_zero p)))
  refine ⟨((g*u.val : ℕ) : ZMod n), ?_, ?_⟩
  · rw [ZMod.val_natCast_of_lt hl]
    exact Nat.dvd_iff_mod_eq_zero.mp ⟨u.val,rfl⟩
  · rw [residue_of_cast hdn,Nat.cast_mul,ZMod.natCast_zmod_val]
    exact mul_div_cancel₀ _ hz

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
