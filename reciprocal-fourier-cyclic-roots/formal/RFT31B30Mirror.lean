module

public import RFT31B31Wave

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- Compare raw entries before applying any power substitutions.
This is reflection at 3, not the shifted reflection used at P32. -/
@[expose] def Mirror30 (r s : Literal) : Prop :=
  ∀ i : Label, s.colour i = r.colour (reflect31 i) ∧
    s.height i = -r.height (reflect31 i)

theorem data_B30 : Mirror30 p30A p30B := by
  unfold Mirror30
  decide

theorem letter_mirror30 {r s : Literal} (h : Mirror30 r s) (q z : ℂ) (i : Label) :
    letter s q z i = letter r q z⁻¹ (reflect31 i) := by
  obtain ⟨hc,hh⟩ := h i
  unfold letter
  rw [hc,hh,zpow_neg,inv_zpow]

/-- The common (ω^k)³ is removed from the ratio at the original k.
Neither k nor either original label of its antipodal pair is permuted. -/
theorem lag_mirror30 {r s : Literal} (h : Mirror30 r s)
    {ω : ℂ} (hω : IsPrimitiveRoot ω 26) (q z : ℂ) (k : Label) :
    lagAt s q ω z k = lagAt r q (ω^25) z⁻¹ k := by
  let F (i j : Label) : ℂ :=
    ((ω^25)^(k.val*i.val) / (ω^25)^(k.val*j.val)) *
    (letter r q z⁻¹ i / letter r q z⁻¹ j)
  change lagAt s q ω z k = ∑ i : Label, ∑ j : Label, F i j
  rw [← both_back31 F]
  unfold lagAt
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [ratio_back31 hω, letter_mirror30 h q z i, letter_mirror30 h q z j]

/-- Swapping the two wave factors puts the original ω back. -/
theorem lag_colour30 {r s : Literal} (h : Mirror30 r s)
    {ω : ℂ} (hω : IsPrimitiveRoot ω 26) (q z : ℂ) (k : Label) :
    lagAt s q ω z k = lagAt r q⁻¹ ω z k := by
  have hω' : ω^25 = ω⁻¹ := by
    apply mul_left_cancel₀ (hω.ne_zero (by decide))
    rw [← pow_succ', hω.pow_eq_one, mul_inv_cancel₀ (hω.ne_zero (by decide))]
  rw [lag_mirror30 h hω, hω']
  simp only [positive_product,inv_pow,inv_inv]
  exact mul_comm _ _

theorem residual_mirror30 {r s : Literal} (h : Mirror30 r s)
    {ω : ℂ} (hω : IsPrimitiveRoot ω 26) (q z : ℂ) (S : Mask) (tgt : ℤ) :
    residual s q ω z S tgt = residual r q (ω^25) z⁻¹ S tgt := by
  unfold residual
  apply congrArg (fun t : ℂ => t - 26*(tgt : ℂ))
  apply Finset.sum_congr rfl
  intro k _
  exact lag_mirror30 h hω q z k

theorem avoid_mirror30 {r s : Literal} (h : Mirror30 r s) (hr : Avoids r) :
    Avoids s := by
  intro q ω z hq hω hz S hs hl tgt hzero
  have hw : IsPrimitiveRoot (ω^25) 26 := hω.pow_of_coprime 25 (by decide)
  obtain ⟨n,hn,e⟩ := hz
  have ti : ∃ m : ℕ, 0 < m ∧ (z⁻¹)^m = 1 :=
    ⟨n,hn,by rw [inv_pow,e,inv_one]⟩
  exact hr q (ω^25) z⁻¹ hq hw ti S hs hl tgt
    ((residual_mirror30 h hω q z S tgt).symm.trans hzero)

end RFT31.OriginalSix.Pilot
