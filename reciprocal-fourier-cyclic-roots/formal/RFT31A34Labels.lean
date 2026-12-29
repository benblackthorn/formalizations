module

public import RFT31A34Products

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank

/-- Contribution of the four power blocks on one side of family 34. -/
@[expose] def phase34 (x : ℂ) (l : Bool) : ℂ :=
  arm34 (dBlock x) (eBlock x) (qBlock x) (fBlock x) l

/-- Family 34 frequency contribution with optional exchange of the two sides. -/
@[expose] def slot34 (y : ℂ) (k : Label) (back : Bool) : ℂ :=
  let p := frequency.symm k
  phase34 (y^p.1.val) (if back then !p.2 else p.2)

/-- Sum of the selected family 34 frequency contributions. -/
@[expose] def slope34 (y : ℂ) (S : Mask) (back : Bool) : ℂ :=
  ∑ k ∈ S, slot34 y k back

theorem lag_pair34 {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (nt : q^3*z⁻¹ ≠ 0)
    (a : Slot) (l : Bool) :
    let t := q^3*z⁻¹
    let x := (ω^2)^a.val
    lagAt p34A q ω z (frequency (a,l)) =
      27-(if frequency (a,l) = 0 then 26 else 0) +
      skew31 q*(t*phase34 x l + t⁻¹*phase34 x (!l)) := by
  have hy := fourier_square hω
  have hx := power13 hy.pow_eq_one a.val
  have hd : (skew31 q)^2= -3 := (colour_pair hq).square
  obtain ⟨hp,hm⟩ := product_pair34 hq hx z
  dsimp only
  rw [positive_product,frequency_power hω]
  by_cases ha : a = 0
  · subst a
    have z0 : frequency (0,false) = 0 := rfl
    have z1 : frequency (0,true) = 13 := rfl
    cases l
    · rw [show node (ω^2) 0 false = (ω^2)^(0 : Slot).val from rfl, hp]
      norm_num [light34,phase34,arm34,dBlock,eBlock,qBlock,fBlock,z0]
    · rw [show node (ω^2) 0 true = -((ω^2)^(0 : Slot).val) from rfl, hm]
      norm_num [shade34,phase34,arm34,dBlock,eBlock,qBlock,fBlock,z1,
        show (13 : Label) ≠ 0 by decide]
      linear_combination -9*hd
  · have ne : (ω^2)^a.val ≠ 1 := by
      intro h
      exact ha (Fin.ext (hy.pow_inj a.isLt (show (0 : Slot).val < 13 by decide)
        (h.trans (pow_zero _).symm)))
    have nk : frequency (a,l) ≠ 0 := by
      intro e
      exact ha (congrArg Prod.fst
        (frequency.injective (e.trans (show (0 : Label) = frequency (0,false) from rfl))))
    obtain ⟨cp,cm⟩ := signed34 (traces_at hx ne) hd nt
    rw [ite_eq_right nk,sub_zero]
    cases l
    · exact hp.trans cp
    · exact hm.trans cm

theorem lag_A34 {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (nt : q^3*z⁻¹ ≠ 0) (k : Label) :
    lagAt p34A q ω z k =
      27-(if k = 0 then 26 else 0) +
      skew31 q*((q^3*z⁻¹)*slot34 (ω^2) k false + (q^3*z⁻¹)⁻¹*slot34 (ω^2) k true) := by
  obtain ⟨⟨a,l⟩,rfl⟩ := frequency.surjective k
  simp only [slot34,frequency.symm_apply_apply]
  exact lag_pair34 hq hω nt a l

/-- The second slope at k is computed with the opposite slot bit,
not by replacing the mask S or by changing t to another variable. -/
theorem residual_A34 {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (nt : q^3*z⁻¹ ≠ 0) (S : Mask) (tgt : ℤ) :
    residual p34A q ω z S tgt =
      (mass S tgt : ℂ) + skew31 q*((q^3*z⁻¹)*slope34 (ω^2) S false +
        (q^3*z⁻¹)⁻¹*slope34 (ω^2) S true) := by
  have h : (∑ k ∈ S, if k = 0 then (26 : ℂ) else 0) =
      if (0 : Label) ∈ S then 26 else 0 := by
    by_cases hc : (0 : Label) ∈ S
    · rw [Finset.sum_eq_single_of_mem 0 hc, ite_eq_left hc, ite_eq_left rfl]
      intro k _ hk
      exact ite_eq_right hk
    · rw [ite_eq_right hc]
      exact Finset.sum_eq_zero fun k hk => ite_eq_right (fun (he : k = 0) => hc (he ▸ hk))
  unfold residual
  simp only [lag_A34 hq hω nt]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold slope34
  by_cases hc : (0 : Label) ∈ S <;> simp [mass, hc] <;> ring

end RFT31.OriginalSix.Pilot
