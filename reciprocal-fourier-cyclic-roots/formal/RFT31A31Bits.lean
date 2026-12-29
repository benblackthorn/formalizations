module

public import RFT31A31Kernels

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank OddBanks

/-- Embedding of rational coefficients in the complex numbers. -/
abbrev scalar31 : ℚ →+* ℂ := algebraMap ℚ ℂ

/-- Number of selected labels in a frequency pair. -/
@[expose] def totalBits (S : Mask) (b : Slot) (i : ℕ) : ℚ :=
  bit S b i false + bit S b i true

/-- Weighted evaluation over the twelve nonzero coefficient slots. -/
@[expose] def use31 (η : ℂ) (d : ℕ → ℚ) (F : ℂ → ℂ) : ℂ :=
  ∑ i : Slot, if i = 0 then 0 else scalar31 (d i.val) * F (η^i.val)

theorem two_bits (S : Mask) (b : Slot) (η : ℂ) (F : ℂ → ℂ) :
    weighted31 S b η F =
      ∑ i : Slot, if i = 0 then 0 else
        scalar31 (bit S b i.val false) * F (η^i.val) +
        scalar31 (bit S b i.val true) * F (-(η^i.val)) := by
  have bh (n : ℕ) (l : Bool) : (bit S b n l : ℂ) = scalar31 (bit S b n l) := by
    by_cases h : frequency (slotAt b n,l) ∈ S <;> simp [bit, h]
  rw [weighted31, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  by_cases hi : i = 0
  · simp [hi]
  · simp only [ite_eq_right hi, bh]
    change scalar31 (bit S b i.val true) * F (-(η^i.val)) +
      scalar31 (bit S b i.val false) * F (η^i.val) = _
    exact add_comm _ _

theorem bits_diagonal (S : Mask) (b : Slot) {η : ℂ} (h : η^13 = 1) :
    weighted31 S b η diagonal31 = use31 η (diff S b) kernelM := by
  rw [two_bits, use31]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨a,d,_⟩ := extract_kernels (power13 h i.val)
  by_cases hi : i = 0
  · simp [hi]
  · rw [ite_eq_right hi, ite_eq_right hi, a, d, diff, map_sub]
    ring

theorem bits_mixed (S : Mask) (b : Slot) {η : ℂ} (h : η^13 = 1) :
    weighted31 S b η mixed31 =
      -use31 η (totalBits S b) chi31 - use31 η (diff S b) kernelN := by
  rw [two_bits]
  unfold use31
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨_,_,a,d⟩ := extract_kernels (power13 h i.val)
  by_cases hi : i = 0
  · simp [hi]
  · simp only [ite_eq_right hi, a, d, diff, totalBits, map_add, map_sub]
    ring

/-- The ordered pairs (1,12),...,(6,7) are all nonzero slots, once.
The zero frequencies were already extracted before this step. -/
theorem pair_sum31 (F : ℕ → ℂ) :
    (∑ i : Slot, if i = 0 then (0 : ℂ) else F i.val) =
    (F 1+F 12)+(F 2+F 11)+(F 3+F 10)+(F 4+F 9)+(F 5+F 8)+(F 6+F 7) := by
  simp only [Slot, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0+ (F 1+ (F 2+ (F 3+ (F 4+ (F 5+ (F 6+ (F 7+
    (F 8+ (F 9+ (F 10+ (F 11+ (F 12+0))))))))))))) = _
  ring

end RFT31.OriginalSix.Pilot
