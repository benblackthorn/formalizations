module

public import Cyc22ActualTwoCutRelationZeroExtension
public import Cyc22ActualPureFourierPrimeSupportBound
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sum

public section

/-! Literal support-card bounds on the actual C22 two-cut relation. Each nonzero support is in
an original shore with a genuinely selected site erased. Initial width at most eleven gives
total support at most ten. In the parity of the erased site, the support size is at most the
original selected parity size minus one, hence at most four if that size was at most five. These
are upper bounds, not claims of full support. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Classical in
/-- Coordinate labels with nonzero coefficients in a tagged relation. -/
@[expose] noncomputable def c22ActualCoordinateCoeffSupport (d : FourierTag22 → ℂ) :
    Finset (Fin 22) :=
  Finset.univ.filter fun a => d (Sum.inl a) ≠ 0

/-- Subset of physical sites of the specified integer parity. -/
@[expose] def c22ActualLiteralParitySlice (U : Finset (Fin 22)) (s : Fin 2) : Finset (Fin 22) :=
  U.filter (fun a => a.val % 2 = s.val)

/-- Support caps of ten with the cut parity losing at least one site on each side. -/
structure C22ActualTwoCutSupportBounds (E : Finset FourierTag22) (d : FourierTag22 → ℂ)
    (a j : Fin 22) : Prop where
  coordinate_total_le_ten : (c22ActualCoordinateCoeffSupport d).card ≤ 10
  fourier_total_le_ten : (c22ActualFourierCoeffSupport d).card ≤ 10
  coordinate_cutParity_card_le (s : Fin 2) (hs : a.val % 2 = s.val) :
    (c22ActualLiteralParitySlice (c22ActualCoordinateCoeffSupport d) s).card ≤
      (c22ActualLiteralParitySlice E.toLeft s).card - 1
  fourier_cutParity_card_le (t : Fin 2) (ht : j.val % 2 = t.val) :
    (c22ActualLiteralParitySlice (c22ActualFourierCoeffSupport d) t).card ≤
      (c22ActualLiteralParitySlice E.toRight t).card - 1

private theorem c22_card_le_original_minus_one_of_subset_erase (S U : Finset (Fin 22))
    (a : Fin 22) (ha : a ∈ U) (hSub : S ⊆ U.erase a) : S.card ≤ U.card - 1 :=
  (Finset.card_le_card hSub).trans_eq (Finset.card_erase_of_mem ha)

private theorem c22_card_cutParity_le_original_minus_one_of_subset_erase (S U : Finset (Fin 22))
    (a : Fin 22) (ha : a ∈ U) (hSub : S ⊆ U.erase a) (s : Fin 2) (hs : a.val % 2 = s.val) :
    (c22ActualLiteralParitySlice S s).card ≤ (c22ActualLiteralParitySlice U s).card - 1 := by
  have ha' : a ∈ c22ActualLiteralParitySlice U s := by
    change a ∈ U.filter (fun b => b.val % 2 = s.val)
    exact Finset.mem_filter.mpr ⟨ha, hs⟩
  apply c22_card_le_original_minus_one_of_subset_erase _ _ a ha'
  intro b hb
  change b ∈ S.filter (fun u => u.val % 2 = s.val) at hb
  obtain ⟨hbs, hParity⟩ := Finset.mem_filter.mp hb
  obtain ⟨hNe, hbu⟩ := Finset.mem_erase.mp (hSub hbs)
  refine Finset.mem_erase.mpr ⟨hNe, ?_⟩
  change b ∈ U.filter (fun u => u.val % 2 = s.val)
  exact Finset.mem_filter.mpr ⟨hbu, hParity⟩

theorem c22Actual_twoCutSupportBounds_of_support_subset_erase
    (E : Finset FourierTag22) (d : FourierTag22 → ℂ) (a j : Fin 22)
    (ha : Sum.inl a ∈ E) (hj : Sum.inr j ∈ E)
    (hLeft : E.toLeft.card ≤ 11) (hRight : E.toRight.card ≤ 11)
    (hCoordinate : ∀ b : Fin 22, d (Sum.inl b) ≠ 0 → b ∈ E.toLeft.erase a)
    (hFourier : ∀ k : Fin 22, d (Sum.inr k) ≠ 0 → k ∈ E.toRight.erase j) :
    C22ActualTwoCutSupportBounds E d a j := by
  classical
  have hCa : a ∈ E.toLeft := Finset.mem_toLeft.mpr ha
  have hFj : j ∈ E.toRight := Finset.mem_toRight.mpr hj
  have hCSub : c22ActualCoordinateCoeffSupport d ⊆ E.toLeft.erase a := by
    intro b hb
    apply hCoordinate b
    simpa only [c22ActualCoordinateCoeffSupport, Finset.mem_filter,
        Finset.mem_univ, true_and] using hb
  have hFSub : c22ActualFourierCoeffSupport d ⊆ E.toRight.erase j := by
    intro k hk
    apply hFourier k
    simpa only [c22ActualFourierCoeffSupport, Finset.mem_filter, Finset.mem_univ, true_and] using hk
  have hC := c22_card_le_original_minus_one_of_subset_erase _ _ a hCa hCSub
  have hF := c22_card_le_original_minus_one_of_subset_erase _ _ j hFj hFSub
  exact ⟨by omega, by omega,
    c22_card_cutParity_le_original_minus_one_of_subset_erase _ _ a hCa hCSub,
    c22_card_cutParity_le_original_minus_one_of_subset_erase _ _ j hFj hFSub⟩

/-- If the two supplied cuts are in selected parities of size at most
five, their own respective remaining support counts are at most four. -/
theorem C22ActualTwoCutSupportBounds.small_cut_parity_cards
    {E : Finset FourierTag22} {d : FourierTag22 → ℂ} {a j : Fin 22}
    (h : C22ActualTwoCutSupportBounds E d a j) (s t : Fin 2)
    (hs : a.val % 2 = s.val) (ht : j.val % 2 = t.val)
    (hSmallC : (c22ActualLiteralParitySlice E.toLeft s).card ≤ 5)
    (hSmallF : (c22ActualLiteralParitySlice E.toRight t).card ≤ 5) :
    (c22ActualLiteralParitySlice (c22ActualCoordinateCoeffSupport d) s).card ≤ 4 ∧
      (c22ActualLiteralParitySlice (c22ActualFourierCoeffSupport d) t).card ≤ 4 := by
  have hC := h.coordinate_cutParity_card_le s hs
  have hF := h.fourier_cutParity_card_le t ht
  exact ⟨by omega, by omega⟩

/-- The same nonzero literal two-cut witness, now with total and
cut-parity support bounds. The chosen labels and the rank gap are
still explicit, and the original flat is unchanged. -/
theorem c22Actual_exists_mixed_capTenRelation_at_two_opposite_cuts
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card ≤ 11) (hRight : E.toRight.card ≤ 11)
    (a j : Fin 22) (ha : Sum.inl a ∈ E) (hj : Sum.inr j ∈ E)
    (hGap : (c22PhysicalProjectiveDecone q).centralRank E + 2 < E.card) :
    ∃ d : FourierTag22 → ℂ, d ≠ 0 ∧ d (Sum.inl a) = 0 ∧ d (Sum.inr j) = 0 ∧
      (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0 ∧
      C22ActualTwoCutSupportBounds E d a j ∧
      ∀ s : Fin 2,
        (∃ b : Fin 22, Sum.inl b ∈ E ∧ b.val % 2 = s.val ∧ d (Sum.inl b) ≠ 0) ∧
        (∃ k : Fin 22, Sum.inr k ∈ E ∧ k.val % 2 = s.val ∧ d (Sum.inr k) ≠ 0) := by
  obtain ⟨d, hd, hC, hF, hRel, hCSupport, hFSupport, hLive⟩ :=
    c22Actual_exists_mixed_fullTagRelation_at_two_opposite_cuts q E hCyc hLeft hRight a j ha hj hGap
  exact ⟨d, hd, hC, hF, hRel,
    c22Actual_twoCutSupportBounds_of_support_subset_erase E d a j ha hj hLeft hRight
      hCSupport hFSupport, hLive⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
