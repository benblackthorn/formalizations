module

public import RFT31TurnShort

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}

variable {p q d : ℕ} [NeZero p]

theorem not_flat (D : Model K ω B) (hω : IsPrimitiveRoot ω n)
    (hb : fixedOrder B 3) (h0 : profile ω B 0 = 1) (hp : p.Prime)
    (hh : ∀ s : ZMod p, column D.vals s = column D.vals (0 : ZMod p)) : False := by
  obtain ⟨P,hi,hP⟩ := prime_place K hp
  let : P.IsPrime := hi
  let f := Ideal.Quotient.mk P
  have hv : readW D 0 = 1 := Subtype.ext ((read_coe D hω hb 0).trans h0)
  have hs : (∑ j, D.vals j) = (p : integers K)*column D.vals (0 : ZMod p) := by
    rw [← sum_column (p := p)]
    simp only [hh,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  have he : f (p : integers K) = 0 := (Ideal.Quotient.eq_zero_iff_mem (I := P)).mpr hP
  have hu : (∑ j, D.vals j) * (∑ j, D.vals j ^ 2) = 1 := by
    simpa [readW,weight,wave] using hv
  rw [hs] at hu
  have hh' := congrArg f hu
  rw [map_mul,map_mul,he,zero_mul,zero_mul,map_one] at hh'
  exact zero_ne_one hh'

theorem prime_fold (D : Model K ω B) (hm : motions K (3*n))
    (hω : IsPrimitiveRoot ω n) (hb : fixedOrder B 3) (h0 : profile ω B 0 = 1)
    (hp : p.Prime) (hq : q.Prime) (hn : n = q*p)
    (hpq : ¬p ∣ 3*q) (hqp : ¬q ∣ p) (h3 : ¬q ∣ 3)
    (he : p ∣ q^d+1) (hc : 3 ∣ q^d+1)
    (hsize : ∀ s : ZMod p, (lane n s).card = q) : connected K (profile ω B) := by
  by_contra hbad
  have hs := spectral_failure D hm hω hb hp hq (by decide : 0 < 1)
    (by rw [pow_one]; exact hn) (by rw [pow_one]; exact hpq) hqp h0 hbad
  obtain ⟨P,hi,hP⟩ := prime_place K hq
  let : P.IsPrime := hi
  let : CharP (↥(integers K) ⧸ P) q := Anchor.char_at hq P hi hP
  let f := Ideal.Quotient.mk P
  apply not_flat D hω hb h0 hp
  apply flat_columns D hω hb h0 f hq h3 hc hqp hsize
  apply collapsed D hω hb f hp hq hn (fun h => hpq (dvd_mul_of_dvd_right h _)) he hc
  intro l hl
  exact (Ideal.Quotient.eq_zero_iff_mem (I := P)).mpr (hs l hl P hi hP)

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
