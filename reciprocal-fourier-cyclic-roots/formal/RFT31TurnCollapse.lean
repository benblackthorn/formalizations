module

public import RFT31TurnPower
public import RFT31TurnFail

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}

variable {p q d g : ℕ} [NeZero p] {R : Type*} [CommRing R] [IsDomain R]
variable [CharP R q]

theorem reduced_wave (D : Model K ω B) (hω : IsPrimitiveRoot ω n)
    (hb : fixedOrder B 3) (f : ↥(integers K) →+* R)
    (hq : q.Prime) (hn : n = g*p) (hpq : ¬p ∣ g)
    (he : p ∣ q^d+1) (hc : 3 ∣ q^d+1)
    (hs : ∀ l : ZMod n, residue p l ≠ 0 → f (readW D l) = 0)
    (hp : p.Prime) (k : ZMod p) (hk : k ≠ 0) :
    f (wave ((D.z^g)^k.val) D.vals) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let l := ((g*k.val : ℕ) : ZMod n)
  have hdn : p ∣ n := ⟨g,hn.trans (Nat.mul_comm g p)⟩
  have hr : residue p l ≠ 0 := by
    rw [show l = ((g*k.val : ℕ) : ZMod n) from rfl,residue_of_cast hdn,
      Nat.cast_mul,ZMod.natCast_zmod_val]
    exact mul_ne_zero (mt (ZMod.natCast_eq_zero_iff _ _).mp hpq) hk
  have hh : D.z ^ l.val = (D.z^g)^k.val := by
    unfold l
    rw [ZMod.val_natCast,periodic (D.frequency hω),pow_mul]
  have hz : ((D.z^g)^k.val)^p = 1 := by
    rw [pow_flip,← pow_mul D.z g p,← hn,D.frequency hω,one_pow]
  have ht := hs l hr
  rw [readW,weight,hh,map_mul,wave_map,wave_map,map_pow f _ (n-1)] at ht
  rw [wave_map]
  apply power_zero hp.pos hdn hq he hc
  · rw [← map_pow,hz,map_one]
  · intro j
    rw [← map_pow,D.cubic hb,map_one]
  · simpa only [map_pow] using ht

theorem collapsed (D : Model K ω B) (hω : IsPrimitiveRoot ω n)
    (hb : fixedOrder B 3) (f : ↥(integers K) →+* R)
    (hp : p.Prime) (hq : q.Prime) (hn : n = g*p) (hpq : ¬p ∣ g)
    (he : p ∣ q^d+1) (hc : 3 ∣ q^d+1)
    (hs : ∀ l : ZMod n, residue p l ≠ 0 → f (readW D l) = 0) (s : ZMod p) :
    (p : R)*f (column D.vals s) = f (∑ j, D.vals j) :=
  columns_constant D hω hn D.vals f (reduced_wave D hω hb f hq hn hpq he hc hs hp) s

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
