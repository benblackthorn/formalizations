module

public import RFT31A34Labels
public import RFT31A35Half

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- The parity test is on k itself, not on the opposite bit used for
the reciprocal slot. Both products reverse sign on the same submask. -/
def signedSlot35 (y : ℂ) (k : Label) (back : Bool) : ℂ :=
  if darkBit33 k = true then -slot34 y k back else slot34 y k back

/-- Sum of signed frequency contributions for family 35. -/
def slope35 (y : ℂ) (S : Mask) (back : Bool) : ℂ :=
  ∑ k ∈ S, signedSlot35 y k back

theorem signed_sum35 (y : ℂ) (S : Mask) (b : Bool) :
    slope35 y S b = slope34 y S b -
      (slope34 y (shaded33 S) b + slope34 y (shaded33 S) b) := by
  unfold slope35 slope34 shaded33
  rw [Finset.sum_filter,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : darkBit33 k = true
  · simp only [signedSlot35,ite_eq_left h]; ring
  · simp [signedSlot35,h]

theorem lag_A35 {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (nt : q^3*z⁻¹ ≠ 0) (k : Label) :
    lagAt p35A q ω z k =
      27-(if k = 0 then 26 else 0) +
      skew31 q*((q^3*z⁻¹)*signedSlot35 ((ω^25)^2) k false +
        (q^3*z⁻¹)⁻¹*signedSlot35 ((ω^25)^2) k true) := by
  have hω' : IsPrimitiveRoot (ω^25) 26 := hω.pow_of_coprime 25 (by decide)
  rw [lag_A35_turn hω,bit_power33 hω]
  by_cases h : darkBit33 k = true
  · have nt' : q^3*(-z)⁻¹ ≠ 0 := by
      rw [inv_neg,mul_neg]
      exact neg_ne_zero.mpr nt
    rw [ite_eq_left h,neg_one_mul,lag_A34 hq hω' nt']
    simp only [signedSlot35,ite_eq_left h,inv_neg,mul_neg]; ring
  · rw [ite_eq_right h,one_mul,lag_A34 hq hω' nt]
    simp only [signedSlot35,ite_eq_right h]

theorem residual_A35 {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (nt : q^3*z⁻¹ ≠ 0) (S : Mask) (tgt : ℤ) :
    residual p35A q ω z S tgt =
      (mass S tgt : ℂ) + skew31 q*((q^3*z⁻¹)*slope35 ((ω^25)^2) S false +
        (q^3*z⁻¹)⁻¹*slope35 ((ω^25)^2) S true) := by
  have h : (∑ k ∈ S, if k = 0 then (26 : ℂ) else 0) =
      if (0 : Label) ∈ S then 26 else 0 := by
    by_cases hc : (0 : Label) ∈ S
    · rw [Finset.sum_eq_single_of_mem 0 hc, ite_eq_left hc, ite_eq_left rfl]
      intro k _ hk
      exact ite_eq_right hk
    · rw [ite_eq_right hc]
      exact Finset.sum_eq_zero fun k hk => ite_eq_right (fun (he : k = 0) => hc (he ▸ hk))
  unfold residual
  simp only [lag_A35 hq hω nt]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,h,Finset.sum_const,nsmul_eq_mul,
    ← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  unfold slope35
  by_cases hc : (0 : Label) ∈ S <;> simp [mass,hc] <;> ring

end RFT31.OriginalSix.Pilot
