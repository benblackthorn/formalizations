module

public import RFT31PrimitiveStatement
public import RFT31TurnAlias

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

theorem ternary_reduction (D : Model K ω B) (hω : IsPrimitiveRoot ω n)
    (hb : fixedOrder B 3) {k : ZMod n} (hk : k ≠ 0) : silent 3 (readW D k) := by
  intro P hp hP
  let : P.IsPrime := hp
  let : CharP (↥(integers K) ⧸ P) 3 := Anchor.char_at Nat.prime_three P hp hP
  let f := Ideal.Quotient.mk P
  have he (j : ZMod n) : f (D.vals j) = 1 := by
    apply prime_power_inj Nat.prime_three 1
    rw [pow_one, ← map_pow,D.cubic hb,map_one,one_pow]
  have hz : wave (D.z^k.val) (fun _ : ZMod n => (1 : integers K)) = 0 := by
    apply Subtype.ext
    change (integers K).subtype (wave _ _) = (integers K).subtype 0
    rw [wave_map,map_zero]
    have ht := character_total hω k
    rw [ite_eq_right hk] at ht
    refine Eq.trans ?_ ht
    apply Finset.sum_congr rfl
    intro j _
    rw [map_pow,show (integers K).subtype D.z = ω from D.hz,map_one,mul_one]
    exact character_flip ω k j
  have hs : f (wave (D.z^k.val) D.vals) = 0 := by
    have hu := congrArg f hz
    rw [wave_map,map_zero] at hu
    rw [wave_map]
    simpa only [he,map_one] using hu
  apply (Ideal.Quotient.eq_zero_iff_mem (I := P)).mp
  rw [readW,weight,map_mul,hs,zero_mul]

theorem natural_silence {q m : ℕ} {u : integers K}
    (hq : q.Prime) (hu : silent q u) (hm : (u : ℂ) = (m : ℂ)) : q ∣ m := by
  have h : u = (m : integers K) := by
    apply Subtype.ext
    change (u : ℂ) = (integers K).subtype (m : integers K)
    rw [hm,map_natCast]
  obtain ⟨P,hp,hP⟩ := prime_place K hq
  let : P.IsPrime := hp
  let : CharP (↥(integers K) ⧸ P) q := Anchor.char_at hq P hp hP
  have he := (Ideal.Quotient.eq_zero_iff_mem (I := P)).mpr (hu P hp hP)
  rw [h,map_natCast] at he
  exact (CharP.cast_eq_zero_iff _ q _).mp he

theorem ternary_mod (D : Model K ω B) (hω : IsPrimitiveRoot ω n)
    (hb : fixedOrder B 3) {k : ZMod n} (hk : k ≠ 0) {m : ℕ}
    (he : profile ω B k = (m : ℂ)) : 3 ∣ m :=
  natural_silence Nat.prime_three (ternary_reduction D hω hb hk)
    ((read_coe D hω hb k).trans he)

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
