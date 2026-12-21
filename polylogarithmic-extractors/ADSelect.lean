module

-- Extract from Approximate Duality, abridged for this project. See PROVENANCE.md.

public import ADRate
import ADBinary
import ADPiece

/-! # Geometric selection for the halving argument (Lemma 8.2, Section 8.2)

A nonempty set `S` inside a coset `y + V` of the ambient group is cut down to its part `T` in
a coset `w + W` chosen by maximising mass times index to the power `b`. The loss in `log₂ |S|`
is at most `b (log₂ |V| - log₂ |W|)`, the uniform law of `T` translated into `W` is spread,
and its collision entropy is at least `log₂ |T|`.
-/

public section
noncomputable section

namespace ApproximateDuality

open Classical

/-- A nonempty set inside a coset of `V` has at most `log₂ |V|` bits. -/
theorem bits_card_le_coset {D : Type} [Fintype D] [AddCommGroup D]
    (S : Finset D) (hne : S.Nonempty) (V : AddSubgroup D) (y : D)
    (hsub : ∀ z ∈ S, z - y ∈ V) : bits (S.card : ℝ) ≤ logSize V := by
  have hcard : S.card ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe S]
    exact Fintype.card_le_of_injective (fun z : S => (⟨z.1 - y, hsub z.1 z.2⟩ : V))
      fun a b h => Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h))
  unfold logSize
  exact bits_le_bits (by exact_mod_cast hne.card_pos) (by exact_mod_cast hcard)

/-- Lemma 8.2, geometric selection: inside a coset `y + V` containing `S`, a coset `w + W`
keeps `T = S ∩ (w + W)` with loss at most `b (log₂ |V| - log₂ |W|)` bits. The uniform law of
`T` translated into `W` is `b`-spread, supported in `S - w`, and has collision entropy at
least `log₂ |T|`. The argument works for every real `b`; positivity is not needed. -/
theorem select_subcoset {D : Type} [Fintype D] [AddCommGroup D]
    (S : Finset D) (hne : S.Nonempty) (V : AddSubgroup D) (y : D)
    (hsub : ∀ z ∈ S, z - y ∈ V) (b : ℝ) :
    ∃ (W : AddSubgroup D) (w : D) (T : Finset D) (r : Law W),
      T.Nonempty ∧ T ⊆ S ∧ (∀ z ∈ T, z - w ∈ W) ∧
      bits (S.card : ℝ) - b * (logSize V - logSize W) ≤ bits (T.card : ℝ) ∧
      isSpread r b ∧ (∀ z : W, 0 < r.mass z → w + (z : D) ∈ S) ∧
      bits (T.card : ℝ) ≤ -bits (∑ z, r.mass z ^ 2) := by
  have hS : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  have hV : cosetMass (uniformLaw S hne) V y = 1 := by
    rw [cosetMass_uniformLaw, Finset.filter_true_of_mem hsub, div_self hS.ne']
  obtain ⟨W, w, hx, hm, hslope⟩ := exists_slope_piece_coset (uniformLaw S hne) b V y hV
  have hc := cosetMass_uniformLaw S hne W w
  have hT : (0 : ℝ) < (S.filter fun z => z - w ∈ W).card :=
    (div_pos_iff_of_pos_right hS).mp (hc ▸ hx)
  have hmass : ∀ z : W, (pieceLaw (uniformLaw S hne) W w hx).mass z =
      (uniformLaw S hne).mass (w + z) / cosetMass (uniformLaw S hne) W w := fun z => by
    simp only [pieceLaw]
  refine ⟨W, w, S.filter fun z => z - w ∈ W, pieceLaw (uniformLaw S hne) W w hx,
    Finset.card_pos.mp (by exact_mod_cast hT), Finset.filter_subset _ _,
    fun z hz => (Finset.mem_filter.mp hz).2, ?_, fun B => slope_entropy hslope B,
    fun z hz => ?_, ?_⟩
  · have hv : 0 < (V.index : ℝ) := by exact_mod_cast AddSubgroup.index_pos
    have hw : 0 < (W.index : ℝ) := by exact_mod_cast AddSubgroup.index_pos
    have hl := bits_le_bits (mul_pos (Real.rpow_pos_of_pos hv b)
      (Real.rpow_pos_of_pos hw (-b))) (hm.trans_eq hc)
    rw [bits_mul_pos (Real.rpow_pos_of_pos hv b) (Real.rpow_pos_of_pos hw (-b)),
      bits_div hT hS] at hl
    unfold bits at hl ⊢
    rw [Real.log_rpow hv, Real.log_rpow hw, mul_div_assoc, mul_div_assoc] at hl
    have e1 := bits_index V
    have e2 := bits_index W
    unfold bits at e1 e2
    rw [e1, e2] at hl
    linarith
  · rw [hmass, div_pos_iff_of_pos_right hx, uniformLaw_mass] at hz
    by_contra hns
    simp [hns] at hz
  · have hpt : ∀ z : W, (pieceLaw (uniformLaw S hne) W w hx).mass z ≤
        ((S.filter fun z => z - w ∈ W).card : ℝ)⁻¹ := fun z => by
      rw [hmass, hc, div_le_iff₀ (div_pos hT hS), uniformLaw_mass]
      calc _ ≤ (S.card : ℝ)⁻¹ := by split_ifs <;> simp
        _ = _ := by field_simp
    have hsq : ∑ z, (pieceLaw (uniformLaw S hne) W w hx).mass z ^ 2 ≤
        ((S.filter fun z => z - w ∈ W).card : ℝ)⁻¹ := calc
      _ ≤ ∑ z, (pieceLaw (uniformLaw S hne) W w hx).mass z *
          ((S.filter fun z => z - w ∈ W).card : ℝ)⁻¹ :=
        Finset.sum_le_sum fun z _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (hpt z) ((pieceLaw _ W w hx).nonneg z)
      _ = _ := by rw [← Finset.sum_mul, (pieceLaw _ W w hx).total, one_mul]
    have := bits_le_bits (sum_sq_mass_pos _) hsq
    rw [bits_inv] at this
    linarith

end ApproximateDuality
