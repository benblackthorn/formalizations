module

public import RFT31PrimitiveBlock
public import RFT31PrimitiveThird

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

variable {P : Finset (ZMod n)}

theorem Excursion.time (H : Excursion ω B x v P) :
    sparseLag v 0 = ((occupied v).card : ℂ) := by
  have ht (j : ZMod n) : v (j+0) * (starRingEnd ℂ) (v j) =
      if v j ≠ 0 then (1 : ℂ) else 0 := by
    rw [add_zero]
    rcases H.entries j with hz|hu
    · rw [hz,zero_mul,ite_eq_right (fun w => w rfl)]
    rw [ite_eq_left (torsion_ne hu),torsion_unit hu]
  simp only [sparseLag,ht,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,occupied,mul_one]

theorem Excursion.subtotal (H : Excursion ω B x v P) (hω : IsPrimitiveRoot ω n) :
    (∑ k ∈ tones ω v, profile ω B k) = ((n*(occupied v).card : ℕ) : ℂ) := by
  calc
    _ = ∑ k ∈ tones ω v, energy ω v k :=
      Finset.sum_congr rfl fun k hk => (H.actual hω k hk).symm
    _ = ∑ k, energy ω v k := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have hz : transform ω v k = 0 := by
        by_contra h
        exact hk (sounded.mpr h)
      rw [energy,hz,zero_mul]
    _ = _ := by
      simpa only [energy_transform hω, Nat.cast_mul, character, neg_zero, ZMod.val_zero,
        pow_zero, one_mul, H.time] using dual hω (sparseLag v) 0

theorem Excursion.integral_sum (H : Excursion ω B x v P) (D : Model K ω B)
    (hω : IsPrimitiveRoot ω n) (hb : fixedOrder B 3) :
    (∑ k ∈ tones ω v, readW D k) = ((n*(occupied v).card : ℕ) : integers K) := by
  apply Subtype.ext
  change (integers K).subtype (∑ k ∈ tones ω v, readW D k) =
    (integers K).subtype ((n*(occupied v).card : ℕ) : integers K)
  have he (k : ZMod n) : (integers K).subtype (readW D k) = profile ω B k :=
    read_coe D hω hb k
  rw [map_sum,map_natCast]
  simpa only [he] using H.subtotal hω

theorem quiet_set (D : Model K ω B) (hω : IsPrimitiveRoot ω n) (hb : fixedOrder B 3)
    (S : Finset (ZMod n)) (h0 : 0 ∉ S) : silent 3 (∑ k ∈ S, readW D k) := by
  intro I hi ht
  apply I.sum_mem
  intro k hk
  exact ternary_reduction D hω hb (fun h => h0 (h ▸ hk)) I hi ht

theorem Excursion.three (H : Excursion ω B x v P) (D : Model K ω B)
    (hω : IsPrimitiveRoot ω n) (hb : fixedOrder B 3) (h0 : 0 ∉ P) (hn : ¬3 ∣ n) :
    3 ∣ (occupied v).card := by
  have hs := quiet_set D hω hb (tones ω v) (fun h => h0 (H.confined h))
  rw [H.integral_sum D hω hb] at hs
  have h := natural_silence (m := n*(occupied v).card) Nat.prime_three hs
    (map_natCast (integers K).subtype _)
  exact (Nat.prime_three.dvd_mul.mp h).resolve_left hn

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
