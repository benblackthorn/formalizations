module

public import RFT31A32Turn

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank

theorem weighted_active32 (S : Mask) (b : Slot) (η v : ℂ) :
    weighted31 S b η (active32 v) =
    weighted31 S b η diagonal32 +
      (v * weighted31 S b η mixed32 - v⁻¹ * star (weighted31 S b η mixed32)) := by
  have hs (F : Slot × Bool → ℂ) :
      star (∑ p, F p) = ∑ p, star (F p) :=
    map_sum (starRingEnd ℂ) F Finset.univ
  unfold weighted31
  rw [hs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨i,l⟩ _
  by_cases hi : i = 0
  · simp [hi]
  · by_cases hm : frequency (slotAt b i.val,l) ∈ S <;>
      simp [hi, bit, hm, active32]

private def tail32 (q ω z : ℂ) (k : Label) : ℂ :=
  lagAt p32A q ω z k - 27 + (if k = 0 then 26 else 0)

private theorem pay_zero32 (q ω z : ℂ) (S : Mask) (tgt : ℤ) :
    residual p32A q ω z S tgt =
    (mass S tgt : ℂ) + ∑ k ∈ S, tail32 q ω z k := by
  have h : (∑ k ∈ S, if k = 0 then (26 : ℂ) else 0) =
      if (0 : Label) ∈ S then 26 else 0 := by
    by_cases hc : (0 : Label) ∈ S
    · rw [Finset.sum_eq_single_of_mem 0 hc, ite_eq_left hc, ite_eq_left rfl]
      intro k _ hk
      exact ite_eq_right hk
    · rw [ite_eq_right hc]
      exact Finset.sum_eq_zero fun k hk => ite_eq_right (fun (he : k = 0) => hc (he ▸ hk))
  unfold residual tail32
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h, Finset.sum_const, nsmul_eq_mul]
  by_cases hc : (0 : Label) ∈ S <;> simp [mass, hc] <;> ring

private theorem tail_turn32 {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (hz : z ≠ 0) {b : Slot} (hb : b ≠ 0)
    (i : Slot) (l : Bool) :
    tail32 q ω z (turn31 hω hb (i,l)) =
    if i = 0 then 0 else skew31 (q^5) * active32 ((q^5)^3*z) (node (eta31 ω b) i l) := by
  unfold tail32
  by_cases hi : i = 0
  · subst i
    rw [turn31_zero, zero_lag32 hq hω hz]
    have z0 : frequency (0,false) = 0 := rfl
    have z1 : frequency (0,true) = 13 := rfl
    cases l <;> norm_num [z0, z1, show (13 : Label) ≠ 0 by decide]
  · have hk : turn31 hω hb (i,l) ≠ 0 := by
      intro he
      have e : turn31 hω hb (0,false) = 0 := by rw [turn31_zero]; rfl
      exact hi (congrArg Prod.fst ((turn31 hω hb).injective (he.trans e.symm)))
    rw [lag_eta32 hq hω hz hb hi l, ite_eq_right hk, ite_eq_right hi]
    ring

/-- Exact ordered physical mask at a single common primitive root η.
No conductor restriction on z beyond being nonzero. -/
theorem residual_A32 {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (hz : z ≠ 0)
    (S : Mask) (tgt : ℤ) {b : Slot} (hb : b ≠ 0) :
    residual p32A q ω z S tgt =
    (mass S tgt : ℂ) + skew31 (q^5) * (
      weighted31 S b (eta31 ω b) diagonal32 +
      (((q^5)^3*z) * weighted31 S b (eta31 ω b) mixed32 -
       ((q^5)^3*z)⁻¹ * star (weighted31 S b (eta31 ω b) mixed32))) := by
  rw [pay_zero32, ← weighted_active32]
  have ht := Equiv.sum_comp (turn31 hω hb)
    (fun k : Label => if k ∈ S then tail32 q ω z k else 0)
  have hf : Finset.univ.filter (fun k : Label => k ∈ S) = S := by
    ext k
    simp
  change (∑ p, if turn31 hω hb p ∈ S then tail32 q ω z (turn31 hω hb p) else 0) =
    (∑ k : Label, if k ∈ S then tail32 q ω z k else 0) at ht
  have hh' : (∑ k : Label, if k ∈ S then tail32 q ω z k else 0) =
      ∑ k ∈ S, tail32 q ω z k := by rw [← Finset.sum_filter, hf]
  rw [hh'] at ht
  rw [← ht, weighted31, Finset.mul_sum]
  apply congrArg ((mass S tgt : ℂ) + ·)
  apply Finset.sum_congr rfl
  rintro ⟨i,l⟩ _
  rw [tail_turn32 hq hω hz hb i l, turn31_apply]
  by_cases hi : i = 0
  · simp [hi]
  · by_cases hm : frequency (slotAt b i.val,l) ∈ S <;> simp [hi, hm, bit]

end RFT31.OriginalSix.Pilot
