module

public import RFT31A30SignedProduct

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank

/-- Signed contribution of a frequency slot in family 30. -/
@[expose] def slot30 (y : ℂ) (p : Slot × Bool) : ℂ :=
  let x := y^p.1.val
  let b := pulse30 (dBlock x) (eBlock x) (qBlock x) (fBlock x)
  if p.2 then -b else b

/-- Sum of the family 30 contributions over the selected frequencies. -/
@[expose] def slope30 (y : ℂ) (S : Mask) : ℂ :=
  ∑ k ∈ S, slot30 y (frequency.symm k)

theorem lag_pair30 {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (nv : q^3*z ≠ 0)
    (a : Slot) (l : Bool) :
    lagAt p30A q ω z (frequency (a,l)) =
      27-(if frequency (a,l) = 0 then 26 else 0) +
      ((q^3*z)-(q^3*z)⁻¹)*slot30 (ω^2) (a,l) := by
  have hy := fourier_square hω
  have hx : ((ω^2)^a.val)^13 = 1 := by
    rw [← pow_mul, Nat.mul_comm a.val 13, pow_mul, hy.pow_eq_one, one_pow]
  obtain ⟨hp,hm⟩ := waves30 hq hx z
  rw [positive_product, frequency_power hω]
  by_cases ha : a = 0
  · subst a
    have z0 : frequency (0,false) = 0 := rfl
    have z1 : frequency (0,true) = 13 := rfl
    cases l
    · rw [show node (ω^2) 0 false = (ω^2)^(0 : Slot).val from rfl, hp]
      norm_num [bright30, slot30, pulse30, dBlock, eBlock, qBlock, fBlock, z0]
    · rw [show node (ω^2) 0 true = -((ω^2)^(0 : Slot).val) from rfl, hm]
      norm_num [dark30, slot30, pulse30, dBlock, eBlock, qBlock, fBlock,
        z1, show (13 : Label) ≠ 0 by decide]
  · have ne : (ω^2)^a.val ≠ 1 := by
      intro h
      exact ha (Fin.ext (hy.pow_inj a.isLt (show (0 : Slot).val < 13 by decide)
        (h.trans (pow_zero _).symm)))
    have nk : frequency (a,l) ≠ 0 := by
      intro e
      exact ha (congrArg Prod.fst
        (frequency.injective (e.trans (show (0 : Label) = frequency (0,false) from rfl))))
    obtain ⟨cp,cm⟩ := products30 (traces_at hx ne) nv
    rw [ite_eq_right nk, sub_zero]
    cases l
    · exact hp.trans cp
    · rw [show node (ω^2) a true = -((ω^2)^a.val) from rfl, hm, cm]
      simp only [slot30, ite_true, mul_neg, sub_eq_add_neg]

theorem lag_A30 {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (nv : q^3*z ≠ 0) (k : Label) :
    lagAt p30A q ω z k = 27-(if k = 0 then 26 else 0) +
      ((q^3*z)-(q^3*z)⁻¹)*slot30 (ω^2) (frequency.symm k) := by
  obtain ⟨⟨a,l⟩,rfl⟩ := frequency.surjective k
  rw [frequency.symm_apply_apply]
  exact lag_pair30 hq hω nv a l

/-- A and C use the original single mask. Both parity bits are kept;
the only constant exception is at the original frequency zero. -/
theorem residual_A30 {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (nv : q^3*z ≠ 0) (S : Mask) (tgt : ℤ) :
    residual p30A q ω z S tgt =
      (mass S tgt : ℂ)+((q^3*z)-(q^3*z)⁻¹)*slope30 (ω^2) S := by
  have h : (∑ k ∈ S, if k = 0 then (26 : ℂ) else 0) =
      if (0 : Label) ∈ S then 26 else 0 := by
    by_cases hc : (0 : Label) ∈ S
    · rw [Finset.sum_eq_single_of_mem 0 hc, ite_eq_left hc, ite_eq_left rfl]
      intro k _ hk
      exact ite_eq_right hk
    · rw [ite_eq_right hc]
      exact Finset.sum_eq_zero fun k hk => ite_eq_right (fun (he : k = 0) => hc (he ▸ hk))
  unfold residual slope30
  simp only [lag_A30 hq hω nv, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    h, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  by_cases hc : (0 : Label) ∈ S <;> simp [mass, hc] <;> ring

end RFT31.OriginalSix.Pilot
