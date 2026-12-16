module

public import ADTuple
public import ADMarton
public import ADDuality
public import ADRate
public import ADIndep
public import ADMatching
public import ADLift
public import ADRelative
public import ADSpectrum
public import ADDeficit
public import ADTensor

/-! Consequences assembled from the paper's reviewed definitions.
The bounded-torsion estimate is proved in `ADMarton`. -/

public section
noncomputable section

namespace ApproximateDuality

/-- Both inequalities of the mixing formula (Theorem 1.4). -/
theorem mixing_holds : mixing := mixing_of_compression compression_holds

/-- The same absolute constant works for the mixing bound and the equal-law growth estimate. -/
theorem growth_of_mixing (h : mixing) : growth := by
  unfold growth
  unfold mixing at h
  obtain ⟨C, hC, hmix⟩ := h
  refine ⟨C, hC, ?_⟩
  intro q t hq ht F _ _ kill p k D _ _ test
  obtain ⟨_, B, hB⟩ := hmix q t hq ht F kill (fun _ => p)
  dsimp only at hB
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hB
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hq)
  have hpos : 0 < C * (q : ℝ) ^ 4 := mul_pos (lt_of_lt_of_le zero_lt_one hC) (pow_pos hq' _)
  rw [div_le_iff₀ hpos, mul_comm _ (C * (q : ℝ) ^ 4)]
  refine le_trans ?_ hB
  by_cases hsize : logSize B ≤ D
  · exact (min_le_right _ _).trans
      ((mul_le_mul_of_nonneg_left (test B hsize) (Nat.cast_nonneg t)).trans
        (le_add_of_nonneg_left (logSize_nonneg B)))
  · exact (min_le_left _ _).trans ((le_of_not_ge hsize).trans
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg t) (collision_nonneg p B))))

/-- Equal-law growth under the quotient test (Theorem 1.4). -/
theorem growth_holds : growth := growth_of_mixing mixing_holds

/-- The full uniform statement of Lemma 4.1. -/
theorem nine_holds : ∃ C : ℝ, 1 ≤ C ∧ nineAt C := by
  obtain ⟨A,hA,h⟩ := list_scale_holds
  exact ⟨A + 8001, by linarith, nine_of_listScale hA h⟩

/-- Weighted duality for every finite abelian group killed by q. -/
theorem duality_holds : duality := by
  apply duality_of_scale
  obtain ⟨A,hA,h⟩ := list_scale_holds
  exact ⟨A, hA, fun q hq => (h q hq).single⟩

/-- Theorem 1.1 from Theorem 1.2: take `q = 2`, the sign pairing and unit weights.
The constant is `2 ^ C` for the constant `C` of Theorem 1.2. -/
theorem binary_of_duality : duality → binary := by
  intro hdual
  obtain ⟨C, hC, hD⟩ := hdual
  refine ⟨(2 : ℝ) ^ C, Real.one_le_rpow (by norm_num) (by linarith), ?_⟩
  intro n p r h _ h0 hhn hbias
  have key := hD 2 le_rfl (Fin n → ZMod 2) (Fin n → ZMod 2) two_nsmul_binary
    (signPairing n) (perfect_signPairing n) p r (fun _ => 1) (fun _ => 1) h
  dsimp only at key
  rw [bits_card_binary] at key
  have hrect := key (fun _ => by simp) (fun _ => by simp) h0 hhn
    (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) (by rw [norm_signBias]; exact hbias)
  rw [← rectangle_signPairing_iff]
  simpa using hrect

/-- Binary approximate duality, including the full range 0 ≤ h ≤ n. -/
theorem binary_of_compression (hc : compression) : binary := by
  obtain ⟨A, hA, hs⟩ := binary_spreadAt hc
  have hl := large_of_spread le_rfl hA hs
  refine ⟨(2 : ℝ) ^ (A + 11 + 6), Real.one_le_rpow one_le_two (by linarith), ?_⟩
  intro n p r h _ h0 hhn hb
  have hrect := rectangle_all le_rfl (by linarith : 5 ≤ A + 11) hl _ _ two_nsmul_binary
    _ (perfect_signPairing n) p r (fun _ => 1) (fun _ => 1) h (fun _ => by simp)
    (fun _ => by simp) h0 (by rwa [bits_card_binary]) (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩)
    (by rw [norm_signBias]; exact hb)
  rw [rectangle_signPairing_iff, bits_card_binary] at hrect
  simpa using hrect

/-- Theorem 1.1 using the character estimate for exponent two. -/
theorem binary_holds : binary := binary_of_duality duality_holds

/-- The uniform estimate for matching vector families. -/
theorem matching_holds : matching := matching_of_duality duality_holds

/-- The rank bound for integer lifts with additive agreement. -/
theorem integerLift_holds : integerLift := integerLift_of_duality duality_holds

/-- The weighted spectral count of Lemma 8.2. -/
theorem spectrum_holds : ∃ C : ℝ, 1 ≤ C ∧ spectrumAt C := by
  obtain ⟨A,hA,h9⟩ := nine_holds
  obtain ⟨B,hB,hrel⟩ := relative_of_deficit hA h9 (deficit_after_spread h9)
  exact ⟨A+B+12, by linarith, spectrum_of_relative hA hB h9 hrel⟩

/-- The repeated-list min-entropy bound and both upper comparisons. -/
theorem repetition_holds : repetition := repetition_of_spectrum spectrum_holds

end ApproximateDuality
