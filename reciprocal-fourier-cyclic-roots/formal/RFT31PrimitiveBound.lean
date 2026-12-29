module

public import RFT31TurnAlias
public import RFT31TernaryOrigin

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

theorem budget (hω : IsPrimitiveRoot ω n) (ha : fixedOrder A 3) (hb : fixedOrder B 3)
    (hm : mating A B) {k : ZMod n} (hk : k ≠ 0) :
    (profile ω B k).re ≤ ((2*(n+1) : ℕ) : ℝ) := by
  have hn : 0 ≤ (profile ω A k).re := by
    rw [profile_eq hω (fixed_torsion ha),energy,Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have he : profile ω B k = ((2*(n+1) : ℕ) : ℂ) - profile ω A k := by
    rw [opposite_profile hω (fixed_torsion hb) (fixed_torsion ha) hm,opposite,
      pooled,ite_eq_right hk,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [he,Complex.sub_re,Complex.natCast_re]
  exact sub_le_self _ hn

theorem bounded_nat (hω : IsPrimitiveRoot ω n) (ha : fixedOrder A 3)
    (hb : fixedOrder B 3) (hm : mating A B) {k : ZMod n} (hk : k ≠ 0)
    {m : ℕ} (he : profile ω B k = (m : ℂ)) : m ≤ 2*(n+1) := by
  have h := budget hω ha hb hm hk
  rw [he,Complex.natCast_re] at h
  exact_mod_cast h

theorem two_nonzero (D : Model K ω B) (hω : IsPrimitiveRoot ω n)
    (hb : fixedOrder B 3) (h0 : profile ω B 0 = 1)
    {g p : ℕ} (hg : 0 < g) (hn : n = 2^g * p)
    {k : ZMod n} (hk : k.val % p = 0) : profile ω B k ≠ 0 := by
  intro hz
  obtain ⟨P,hi,hP⟩ := prime_place K Nat.prime_two
  let : P.IsPrime := hi
  have he := alias_eq (k := k) (l := 0) D hω hb Nat.prime_two hg hn
    (by rw [ZMod.val_zero,Nat.zero_mod,hk]) P hi hP
  have hv : readW D k = 0 := Subtype.ext ((read_coe D hω hb k).trans hz)
  have hw : readW D 0 = 1 := Subtype.ext ((read_coe D hω hb 0).trans h0)
  rw [hv,hw,map_zero,map_one] at he
  exact zero_ne_one he

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
