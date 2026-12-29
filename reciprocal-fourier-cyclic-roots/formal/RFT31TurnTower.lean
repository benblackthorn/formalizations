module

public import RFT31TurnPair
public import RFT31TernaryPrime

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}

variable {p b d : ℕ} [NeZero p]

theorem tower (hp : p.Prime) (h2p : ¬2 ∣ p) (hp2 : ¬p ∣ 3*2^b)
    (hb' : 0 < b) (hn : n = 2^b*p) (he : p ∣ 2^d+1) (hc : 3 ∣ 2^d+1)
    (hcard : ∀ s : ZMod p, (lane n s).card = 2^b) : atLength n := by
  intro A B ha hb hm
  obtain ⟨ω,hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω n :=
    ⟨_,Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩
  let : NeZero (3*n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne _)⟩
  obtain ⟨E,hE⟩ := build_field (3*n)
  obtain ⟨C⟩ := model hE hω ha
  obtain ⟨D⟩ := model hE hω hb
  apply from_known_opposite hω D.base (fixed_torsion ha) hb hm (D.membership hω hb)
  by_contra hbad
  have hs := spectral_failure D hE hω hb hp Nat.prime_two hb' hn hp2 h2p
    (zero_value_ternary hω ha hb hm) hbad
  obtain ⟨P,hi,hP⟩ := prime_place E Nat.prime_two
  let : P.IsPrime := hi
  let : CharP (↥(integers E) ⧸ P) 2 := Anchor.char_at Nat.prime_two P hi hP
  let f := Ideal.Quotient.mk P
  have hD (k : ZMod n) (hk : residue p k ≠ 0) : f (readW D k) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem (I := P)).mpr (hs k hk P hi hP)
  have hC := other_zero C D hω ha hb hm f hD
  have hd : ¬p ∣ 2^b := fun h => hp2 (dvd_mul_of_dvd_right h _)
  have h2 : 2 ∣ n := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hb'.ne'
    rw [hn,ha,pow_succ',mul_assoc]
    exact ⟨_,rfl⟩
  exact incompatible C D hω ha hb hm f hp hn h2
    (equal_parity C hω ha f hp hn hd h2p he hc hcard hC)
    (equal_parity D hω hb f hp hn hd h2p he hc hcard hD)

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
