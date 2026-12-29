module

public import RFT31TurnStatement
public import RFT31IncidenceLags

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}

omit [NeZero n] in
theorem model (hm : motions K (3*n)) (hω : IsPrimitiveRoot ω n)
    (hb : fixedOrder B 3) : Nonempty (Model K ω B) := by
  refine ⟨⟨⟨ω, hm.1 ω ?_⟩, fun j => ⟨B j, hm.1 (B j) ?_⟩, rfl, fun _ => rfl⟩⟩
  · rw [Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  · rw [pow_mul, hb.2, one_pow]

omit [NeZero n] in
theorem Model.frequency (D : Model K ω B) (hω : IsPrimitiveRoot ω n) : D.z ^ n = 1 := by
  apply Subtype.ext
  change (integers K).subtype (D.z^n) = (integers K).subtype 1
  rw [map_pow, map_one]
  change (D.z : ℂ)^n = 1
  rw [D.hz,hω.pow_eq_one]

omit [NeZero n] in
theorem Model.cubic (D : Model K ω B) (hb : fixedOrder B 3) (j : ZMod n) :
    D.vals j ^ 3 = 1 := by
  apply Subtype.ext
  change (integers K).subtype (D.vals j^3) = (integers K).subtype 1
  rw [map_pow, map_one]
  change (D.vals j : ℂ)^3 = 1
  rw [D.hval,hb.2]

theorem wave_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (z : R) (y : ZMod n → R) : f (wave z y) = wave (f z) (fun j => f (y j)) := by
  simp only [wave,map_sum,map_mul,map_pow]

theorem weight_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (z : R) (y : ZMod n → R) (k : ZMod n) :
    f (weight z y k) = weight (f z) (fun j => f (y j)) k := by
  simp only [weight,wave_map,map_mul,map_pow]

theorem star_power {x : ℂ} {d : ℕ} (hd : 0 < d) (he : x ^ d = 1) :
    (starRingEnd ℂ) x = x^(d-1) := by
  have ht : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨d,hd,he⟩
  apply mul_left_cancel₀ (torsion_ne ht)
  rw [torsion_unit ht, ← pow_succ',Nat.sub_add_cancel hd,he]

theorem read_coe (D : Model K ω B) (hω : IsPrimitiveRoot ω n)
    (hb : fixedOrder B 3) (k : ZMod n) : (readW D k : ℂ) = profile ω B k := by
  change (integers K).subtype (weight D.z D.vals k) = _
  rw [weight_map]
  change weight (D.z : ℂ) (fun j => (D.vals j : ℂ)) k = _
  rw [D.hz,show (fun j => (D.vals j : ℂ)) = B from funext D.hval,
    profile_eq hω (fixed_torsion hb)]
  simp only [weight,wave,energy,transform,character,map_sum,map_mul,map_pow,
    star_power (NeZero.pos n) hω.pow_eq_one, fun j => star_power hb.1 (hb.2 j),
    pow_flip ω (n-1) k.val]

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
