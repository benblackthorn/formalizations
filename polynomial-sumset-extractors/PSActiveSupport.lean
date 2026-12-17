module

public import PSFlatData

/-! Monomial supports on a coordinate flat and its translates by single unit vectors. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n k r j d : ℕ}

private def degreeSubsets (u : Finset (Fin n)) (lo hi : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.Icc lo hi).biUnion fun i => u.powersetCard i

private theorem mem_degreeSubsets {u s : Finset (Fin n)} {lo hi : ℕ}
    (hs : s ⊆ u) (hl : lo ≤ s.card) (hu : s.card ≤ hi) :
    s ∈ degreeSubsets u lo hi :=
  Finset.mem_biUnion.mpr ⟨s.card, Finset.mem_Icc.mpr ⟨hl, hu⟩,
    Finset.mem_powersetCard.mpr ⟨hs, rfl⟩⟩

private theorem card_degreeSubsets (u : Finset (Fin n)) (lo hi : ℕ) :
    (degreeSubsets u lo hi).card ≤ ∑ i ∈ Finset.Icc lo hi, u.card.choose i := by
  calc
    _ ≤ ∑ i ∈ Finset.Icc lo hi, (u.powersetCard i).card := Finset.card_biUnion_le
    _ = _ := by simp only [Finset.card_powersetCard]

private theorem card_activeTerms (hkr : k ≤ r) (hrn : r ≤ n) :
    (activeTerms n (d + 1) k r j).card ≤
      (∑ i ∈ Finset.Icc j (d + 1), k.choose i) +
      (r - k) * ∑ i ∈ Finset.Icc (j - 1) d, k.choose i := by
  let base := (Finset.range k).attachFin fun _ hi =>
    (Finset.mem_range.mp hi).trans_le (hkr.trans hrn)
  let extra := (Finset.Ico k r).attachFin fun _ hi =>
    (Finset.mem_Ico.mp hi).2.trans_le hrn
  have hbase (i : Fin n) : i ∈ base ↔ i.val < k := by simp [base]
  calc
    _ ≤ (degreeSubsets base j (d + 1) ∪
        Finset.image₂ insert extra (degreeSubsets base (j - 1) d)).card := by
      apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro s hs
      obtain ⟨hj, hr, hone⟩ := (Finset.mem_filter.mp hs).2
      apply Finset.mem_union.mpr
      by_cases hsub : s.val ⊆ base
      · exact Or.inl (mem_degreeSubsets hsub hj s.property)
      obtain ⟨e, he, heout⟩ := Finset.not_subset.mp hsub
      have hke := le_of_not_gt (mt (hbase e).mpr heout)
      have hext : e ∈ extra :=
        (Finset.mem_attachFin _).mpr (Finset.mem_Ico.mpr ⟨hke, hr e he⟩)
      have hrest : s.val.erase e ⊆ base := by
        intro i hi
        obtain ⟨hne, his⟩ := Finset.mem_erase.mp hi
        apply (hbase i).mpr
        by_contra! hki
        exact hne (Finset.card_le_one_iff.mp hone (Finset.mem_filter.mpr ⟨his, hki⟩)
          (Finset.mem_filter.mpr ⟨he, hke⟩))
      refine Or.inr (Finset.mem_image₂.mpr
        ⟨e, hext, s.val.erase e, mem_degreeSubsets hrest ?_ ?_, Finset.insert_erase he⟩)
      · rw [Finset.card_erase_of_mem he]
        exact Nat.sub_le_sub_right hj 1
      · exact Nat.succ_le_succ_iff.mp ((Finset.card_erase_add_one he).trans_le s.property)
    _ ≤ (degreeSubsets base j (d + 1)).card +
        extra.card * (degreeSubsets base (j - 1) d).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_image₂_le _ _ _) _)
    _ ≤ _ := by
      simpa only [base, extra, Finset.card_attachFin, Finset.card_range, Nat.card_Ico] using
        Nat.add_le_add (card_degreeSubsets base j (d + 1))
          (Nat.mul_le_mul_left extra.card (card_degreeSubsets base (j - 1) d))

private theorem active_of_nonzero {D : ℕ} (hkr : k ≤ r) {s : Term n D} (hj : j ≤ s.val.card)
    {x y : V n} (hx : x ∈ initialFlat n k) (hy : y ∈ extendedFlat n k r)
    (hmon : mon (x + y) s.val ≠ 0) : s ∈ activeTerms n D k r j := by
  let extra := s.val.filter fun i => k ≤ i.val
  have hyne (i : Fin n) (hi : i ∈ extra) : y i ≠ 0 := by
    obtain ⟨his, hki⟩ := Finset.mem_filter.mp hi
    intro hzero
    apply hmon
    apply Finset.prod_eq_zero his
    rw [Pi.add_apply, (Finset.mem_filter.mp hx).2 i hki, hzero, zero_add]
  suffices hs : (∀ i ∈ extra, i.val < r) ∧ extra.card ≤ 1 by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, ?_, hs.2⟩
    intro i hi
    rcases lt_or_ge i.val k with hlt | hki
    · exact hlt.trans_le hkr
    · exact hs.1 i (Finset.mem_filter.mpr ⟨hi, hki⟩)
  rcases Finset.mem_union.mp hy with hy | hy
  · have hempty : extra = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hyne i hi ((Finset.mem_filter.mp hy).2 i (Finset.mem_filter.mp hi).2)
    simp [hempty]
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    have heq (i : Fin n) (hi : i ∈ extra) : i = e := by
      by_contra hne
      exact hyne i hi (Pi.single_eq_of_ne hne _)
    refine ⟨?_, Finset.card_le_one.mpr fun a ha b hb => (heq a ha).trans (heq b hb).symm⟩
    intro i hi
    rw [heq i hi]
    exact (Finset.mem_filter.mp he).2.2

/-- On the sumset, a surviving monomial uses only the first k coordinates and at most
one extra coordinate below r. Counting these supports gives the two binomial sums. -/
theorem active_support : ActiveSupport := by
  intro n d k r j hkr hrn
  refine ⟨card_activeTerms hkr hrn, ?_⟩
  intro s hj hinactive x hx y hy
  by_contra hmon
  exact hinactive (active_of_nonzero hkr hj hx hy hmon)

end PolynomialSums
