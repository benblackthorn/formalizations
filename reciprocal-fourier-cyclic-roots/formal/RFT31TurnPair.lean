module

public import RFT31TurnFourth

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}

variable {A : ZMod n → ℂ} {R : Type*} [CommRing R] [IsDomain R] [CharP R 2]
variable {p g : ℕ} [NeZero p]

theorem pair_read (C : Model K ω A) (D : Model K ω B) (hω : IsPrimitiveRoot ω n)
    (ha : fixedOrder A 3) (hb : fixedOrder B 3) (hm : mating A B)
    (k : ZMod n) (hk : k ≠ 0) :
    readW C k + readW D k = 2*((n : integers K)+1) := by
  apply Subtype.ext
  change (integers K).subtype (readW C k + readW D k) =
    (integers K).subtype (2*((n : integers K)+1))
  have ht : (integers K).subtype 2 = 2 := by
    simpa only [Nat.cast_ofNat] using map_natCast (integers K).subtype 2
  rw [map_add, map_mul _ 2, ht, map_add, map_natCast, map_one]
  change (readW C k : ℂ) + (readW D k : ℂ) = _
  rw [read_coe C hω ha,read_coe D hω hb,
    opposite_profile hω (fixed_torsion hb) (fixed_torsion ha) hm,opposite,pooled,ite_eq_right hk]
  ring

omit [IsDomain R] [NeZero p] in
theorem other_zero (C : Model K ω A) (D : Model K ω B) (hω : IsPrimitiveRoot ω n)
    (ha : fixedOrder A 3) (hb : fixedOrder B 3) (hm : mating A B)
    (f : ↥(integers K) →+* R)
    (hD : ∀ k : ZMod n, residue p k ≠ 0 → f (readW D k) = 0) :
    ∀ k : ZMod n, residue p k ≠ 0 → f (readW C k) = 0 := by
  intro k hk
  have hne : k ≠ 0 := by
    intro h
    apply hk
    rw [h,residue,ZMod.val_zero,Nat.cast_zero]
  have ht : f 2 = 0 := by
    simpa only [Nat.cast_ofNat,CharP.ofNat_eq_zero R 2] using map_natCast f 2
  have hh := congrArg f (pair_read C D hω ha hb hm k hne)
  rw [map_add,hD k hk,add_zero,map_mul _ 2,ht,zero_mul] at hh
  exact hh

theorem incompatible (C : Model K ω A) (D : Model K ω B) (hω : IsPrimitiveRoot ω n)
    (ha : fixedOrder A 3) (hb : fixedOrder B 3) (hm : mating A B)
    (f : ↥(integers K) →+* R) (hp : p.Prime) (hn : n = g*p) (he : 2 ∣ n)
    (hC : sameParity C p) (hD : sameParity D p) : False := by
  have hg : 0 < g := Nat.pos_of_ne_zero (fun h => (NeZero.ne n) (by rw [hn,h,zero_mul]))
  have hne : (g : ZMod n) ≠ 0 := by
    have hl : g < n := by
      rw [hn]
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hg
    intro h
    exact (Nat.not_le_of_gt hl) (Nat.le_of_dvd hg ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hh := pair_read C D hω ha hb hm g hne
  obtain ⟨a,hu⟩ := four_weight C hω hC hn hp.one_lt
  obtain ⟨b,hv⟩ := four_weight D hω hD hn hp.one_lt
  rw [hu,hv,show 4*a+4*b = 2*(2*(a+b)) by ring] at hh
  have h := congrArg f (mul_left_cancel₀ (by norm_num : (2 : integers K) ≠ 0) hh)
  have ht : f 2 = 0 := by
    simpa only [Nat.cast_ofNat,CharP.ofNat_eq_zero R 2] using map_natCast f 2
  rw [map_mul,ht,zero_mul,map_add,map_natCast,(CharP.cast_eq_zero_iff R 2 n).mpr he,
    zero_add,map_one] at h
  exact zero_ne_one h

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
