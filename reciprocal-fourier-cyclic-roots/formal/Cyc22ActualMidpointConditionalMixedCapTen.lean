module

public import Cyc22ActualTwoCutSupportCards
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sum

public section

/-! Choose actual cuts in the smaller literal parity of each balanced C22 midpoint shore. An
initial mixed witness provides selected labels of both parities; a fresh relation from the two
chosen cuts is the one used for the support bounds. The cap-ten parity obstruction is an
explicit external hypothesis, not proved here. No unconditional rank floor, classification, or
census. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

private theorem c22_literalParitySlice_cards_add (U : Finset (Fin 22)) :
    (c22ActualLiteralParitySlice U 0).card + (c22ActualLiteralParitySlice U 1).card = U.card := by
  have hParity (a : Fin 22) : (¬ a.val % 2 = (0 : Fin 2).val) ↔ a.val % 2 = (1 : Fin 2).val := by
    have h := Nat.mod_lt a.val (by decide : (0 : ℕ) < 2)
    change a.val % 2 ≠ 0 ↔ a.val % 2 = 1
    omega
  have hOther : U.filter (fun a : Fin 22 => ¬ a.val % 2 = (0 : Fin 2).val) =
      c22ActualLiteralParitySlice U 1 := by
    ext a
    simp only [c22ActualLiteralParitySlice, Finset.mem_filter, hParity a]
  have hTotal := Finset.card_filter_add_card_filter_not (s := U)
    (fun a : Fin 22 => a.val % 2 = (0 : Fin 2).val)
  rw [hOther] at hTotal
  exact hTotal

/-- At width eleven, a parity slice of size at most five is the smaller
one, since the opposite slice then has size at least six. Positivity
and the actual cut label come from the supplied live-parity witnesses. -/
theorem c22Actual_literalWidthEleven_has_smallParityCut (U : Finset (Fin 22))
    (hWidth : U.card = 11)
    (hLive : ∀ s : Fin 2, ∃ a : Fin 22, a ∈ U ∧ a.val % 2 = s.val) :
    ∃ (s : Fin 2) (a : Fin 22), a ∈ U ∧ a.val % 2 = s.val ∧
      1 ≤ (c22ActualLiteralParitySlice U s).card ∧ (c22ActualLiteralParitySlice U s).card ≤ 5 := by
  have hTotal := c22_literalParitySlice_cards_add U
  have hSmall : ∃ s : Fin 2, (c22ActualLiteralParitySlice U s).card ≤ 5 := by
    by_cases hZero : (c22ActualLiteralParitySlice U 0).card ≤ 5
    · exact ⟨0, hZero⟩
    · exact ⟨1, by omega⟩
  obtain ⟨s, hs⟩ := hSmall
  obtain ⟨a, ha, hPar⟩ := hLive s
  have haSlice : a ∈ c22ActualLiteralParitySlice U s := by
    change a ∈ U.filter (fun b => b.val % 2 = s.val)
    exact Finset.mem_filter.mpr ⟨ha, hPar⟩
  exact ⟨s, a, ha, hPar, Finset.one_le_card.mpr ⟨a, haSlice⟩, hs⟩

/-- The separately required mixed cap-ten implication on actual form
relations: at least one of the two supports has five labels of each
physical parity. At cap ten this means a 5+5 support on that shore. -/
@[expose] def C22ActualMixedCapTenParityObstruction (q : C22ProjectiveRoot) : Prop :=
  ∀ d : FourierTag22 → ℂ, d ≠ 0 →
    (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0 →
    (c22ActualCoordinateCoeffSupport d).card ≤ 10 →
    (c22ActualFourierCoeffSupport d).card ≤ 10 →
    (∀ s : Fin 2,
      (∃ a : Fin 22, a.val % 2 = s.val ∧ d (Sum.inl a) ≠ 0) ∧
      (∃ j : Fin 22, j.val % 2 = s.val ∧ d (Sum.inr j) ≠ 0)) →
    (∀ s : Fin 2, 5 ≤ (c22ActualLiteralParitySlice (c22ActualCoordinateCoeffSupport d) s).card) ∨
    (∀ t : Fin 2, 5 ≤ (c22ActualLiteralParitySlice (c22ActualFourierCoeffSupport d) t).card)

/-- A literal midpoint rank gap is incompatible with the supplied
mixed cap-ten hypothesis. No lower-band cyclic-flat exclusion is used. -/
theorem c22Actual_midpoint_rankGap_false_of_mixedCapTenParityObstruction
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hM10 : C22ActualMixedCapTenParityObstruction q)
    (hGap : (c22PhysicalProjectiveDecone q).centralRank E + 2 < E.card) : False := by
  have hLeftPos : 0 < E.toLeft.card := by omega
  have hRightPos : 0 < E.toRight.card := by omega
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hLeftPos
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hRightPos
  obtain ⟨d₀, _, _, _, _, _, hLive₀⟩ :=
    c22Actual_exists_mixed_capTenRelation_at_two_opposite_cuts q E hCyc hLeft.le hRight.le
      a₀ j₀ (Finset.mem_toLeft.mp ha₀) (Finset.mem_toRight.mp hj₀) hGap
  have hLiveLeft (s : Fin 2) : ∃ a : Fin 22, a ∈ E.toLeft ∧ a.val % 2 = s.val := by
    obtain ⟨a, ha, hPar, _⟩ := (hLive₀ s).1
    exact ⟨a, Finset.mem_toLeft.mpr ha, hPar⟩
  have hLiveRight (t : Fin 2) : ∃ j : Fin 22, j ∈ E.toRight ∧ j.val % 2 = t.val := by
    obtain ⟨j, hj, hPar, _⟩ := (hLive₀ t).2
    exact ⟨j, Finset.mem_toRight.mpr hj, hPar⟩
  obtain ⟨s, a, ha, haPar, _haPos, haSmall⟩ :=
    c22Actual_literalWidthEleven_has_smallParityCut E.toLeft hLeft hLiveLeft
  obtain ⟨t, j, hj, hjPar, _hjPos, hjSmall⟩ :=
    c22Actual_literalWidthEleven_has_smallParityCut E.toRight hRight hLiveRight
  obtain ⟨d, hd, _, _, hRel, hBounds, hLive⟩ :=
    c22Actual_exists_mixed_capTenRelation_at_two_opposite_cuts q E hCyc hLeft.le hRight.le
      a j (Finset.mem_toLeft.mp ha) (Finset.mem_toRight.mp hj) hGap
  have hBoth (p : Fin 2) :
      (∃ b : Fin 22, b.val % 2 = p.val ∧ d (Sum.inl b) ≠ 0) ∧
      (∃ k : Fin 22, k.val % 2 = p.val ∧ d (Sum.inr k) ≠ 0) := by
    obtain ⟨⟨b, _, hb, hbn⟩, ⟨k, _, hk, hkn⟩⟩ := hLive p
    exact ⟨⟨b, hb, hbn⟩, ⟨k, hk, hkn⟩⟩
  obtain ⟨hSmallC, hSmallF⟩ := hBounds.small_cut_parity_cards s t haPar hjPar haSmall hjSmall
  rcases hM10 d hd hRel hBounds.coordinate_total_le_ten hBounds.fourier_total_le_ten hBoth with
    hFiveC | hFiveF
  · have hFive := hFiveC s
    omega
  · have hFive := hFiveF t
    omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
