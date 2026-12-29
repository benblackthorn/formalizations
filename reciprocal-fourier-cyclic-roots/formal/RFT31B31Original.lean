module

public import RFT31B31Wave

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

theorem lag_B31 {q ω : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (z : ℂ) (k : Label) :
    lagAt p31B q ω z k = lagAt p31A (q^7) (ω^25) z⁻¹ k := by
  let F (i j : Label) : ℂ :=
    ((ω^25)^(k.val*i.val) / (ω^25)^(k.val*j.val)) *
    (letter p31A (q^7) z⁻¹ i / letter p31A (q^7) z⁻¹ j)
  change lagAt p31B q ω z k = ∑ i : Label, ∑ j : Label, F i j
  rw [← both_back31 F]
  unfold lagAt
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [ratio_back31 hω, mirror_letter31 hq z i, mirror_letter31 hq z j]

theorem residual_B31 {q ω : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (z : ℂ) (S : Mask) (tgt : ℤ) :
    residual p31B q ω z S tgt = residual p31A (q^7) (ω^25) z⁻¹ S tgt := by
  unfold residual
  apply congrArg (fun t : ℂ => t - 26*(tgt : ℂ))
  apply Finset.sum_congr rfl
  intro k _
  exact lag_B31 hq hω z k

/-- The original B row, without a forced order on the torsion parameter. -/
theorem avoids_B31 : Avoids p31B := by
  intro q ω z hq hω hz S hs hl tgt hzero
  have q' : IsPrimitiveRoot (q^7) 12 := hq.pow_of_coprime 7 (by decide)
  have ω' : IsPrimitiveRoot (ω^25) 26 := hω.pow_of_coprime 25 (by decide)
  obtain ⟨n,hn,e⟩ := hz
  have tz : ∃ m : ℕ, 0 < m ∧ (z⁻¹)^m = 1 :=
    ⟨n,hn,by rw [inv_pow,e,inv_one]⟩
  exact avoids_A31 (q^7) (ω^25) z⁻¹ q' ω' tz S hs hl tgt
    ((residual_B31 hq hω z S tgt).symm.trans hzero)

end RFT31.OriginalSix.Pilot
