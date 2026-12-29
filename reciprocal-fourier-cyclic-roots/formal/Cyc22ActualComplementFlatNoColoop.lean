module

public import Cyc22LiteralResidualComplementInvariant

public section

/-! Pointwise flat/no-coloop duality on the original selected C22 labels. Recover the rank
identity algebraically from the public signed residual invariance, without re-proving the
same-label Fourier self-duality. No geometry, balance, width exclusion, or family coverage. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

private theorem c22MinorComplRank_from_signedDeficit (q : C22ProjectiveRoot)
    (U V : Finset (Fin 22)) :
    (c22OrderedFourierMinor q U V).rank + 22 =
      U.card + V.card + (c22OrderedFourierMinor q Uᶜ Vᶜ).rank := by
  have hU := c22_compl_card_add_card U
  have hV := c22_compl_card_add_card V
  have hSign := (c22_selectedEulerSign_eq_residualEulerSign U V).trans
    (c22_selectedEulerSign_eq_residualEulerSign V Uᶜ)
  have hSigned := c22LiteralResidualSignedDeficit_compl q U V
  change (-1 : ℤ) ^ ((Uᶜ).card + (Vᶜ).card) *
      (((min (Uᶜ).card (Vᶜ).card : ℕ) : ℤ) - ((c22OrderedFourierMinor q Uᶜ Vᶜ).rank : ℤ)) =
    (-1 : ℤ) ^ (U.card + V.card) *
      (((min U.card V.card : ℕ) : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ)) at hSigned
  rw [← hSign] at hSigned
  have hDef := mul_left_cancel₀ (pow_ne_zero (U.card + V.card) (by decide : (-1 : ℤ) ≠ 0)) hSigned
  rcases le_total U.card V.card with h | h
  · have hc : (Vᶜ).card ≤ (Uᶜ).card := by omega
    rw [min_eq_right hc, min_eq_left h] at hDef
    omega
  · have hc : (Uᶜ).card ≤ (Vᶜ).card := by omega
    rw [min_eq_left hc, min_eq_right h] at hDef
    omega

/-- The dual rank identity on the actual original set, exposed for
pointwise complement consumers. -/
theorem c22Actual_centralRank_add_order_eq_compl_add_card (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) :
    (c22PhysicalProjectiveDecone q).centralRank E + 22 =
      (c22PhysicalProjectiveDecone q).centralRank Eᶜ + E.card := by
  let D := c22PhysicalProjectiveDecone q
  let I := E.toLeft
  let J := E.toRight
  have hE : c22SelectedTaggedLabels I J = E :=
    (c22SelectedTaggedLabels_eq_disjSum I J).trans (Finset.toLeft_disjSum_toRight (u := E))
  have hEc : c22SelectedTaggedLabels Iᶜ Jᶜ = Eᶜ := by
    ext l
    cases l with
    | inl a => simp only [I, c22Inl_mem_selectedTaggedLabels, Finset.mem_compl, Finset.mem_toLeft]
    | inr j => simp only [J, c22Inr_mem_selectedTaggedLabels, Finset.mem_compl, Finset.mem_toRight]
  have hL : D.centralRank E = I.card + (c22OrderedFourierMinor q J Iᶜ).rank := by
    calc
      _ = D.centralRank (c22SelectedTaggedLabels I J) := congrArg D.centralRank hE.symm
      _ = _ := by
        simpa only [Finset.compl_eq_univ_sdiff] using c22CentralRank_selectedTaggedLabels q I J
  have hR : D.centralRank Eᶜ = (Iᶜ).card + (c22OrderedFourierMinor q Jᶜ (Iᶜ)ᶜ).rank := by
    calc
      _ = D.centralRank (c22SelectedTaggedLabels Iᶜ Jᶜ) := congrArg D.centralRank hEc.symm
      _ = _ := by
        simpa only [Finset.compl_eq_univ_sdiff] using c22CentralRank_selectedTaggedLabels q Iᶜ Jᶜ
  have hCard : E.card = I.card + J.card := (Finset.card_toLeft_add_card_toRight (u := E)).symm
  have hResidual := c22MinorComplRank_from_signedDeficit q J Iᶜ
  change D.centralRank E + 22 = D.centralRank Eᶜ + E.card
  rw [hL, hR, hCard]
  omega

/-- No original selected tag has a rank drop on deletion. -/
@[expose] def C22CentralRankNoColoop (q : C22ProjectiveRoot) (E : Finset FourierTag22) : Prop :=
  ∀ i : FourierTag22, i ∈ E →
    (c22PhysicalProjectiveDecone q).centralRank (E.erase i) =
      (c22PhysicalProjectiveDecone q).centralRank E

/-- A flat of the actual arrangement is the complement of a coloop-free
selected set, with no change of labels or of the primitive root. -/
theorem c22Actual_rankFlat_iff_compl_noColoop (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) :
    IsLabelRankFlat (c22PhysicalProjectiveDecone q).centralRank E ↔
      C22CentralRankNoColoop q Eᶜ := by
  let D := c22PhysicalProjectiveDecone q
  let r := D.centralRank
  let : Module.Finite ℂ C22ProjectiveForm :=
    Module.Finite.of_basis ((Pi.basisFun ℂ (Fin 22)).dualBasis)
  change (∀ i : FourierTag22, i ∉ E → r E < r (insert i E)) ↔
    ∀ i : FourierTag22, i ∈ Eᶜ → r (Eᶜ.erase i) = r Eᶜ
  have hBase : r E + 22 = r Eᶜ + E.card := c22Actual_centralRank_add_order_eq_compl_add_card q E
  have hInsert (i : FourierTag22) (hi : i ∉ E) :
      r (insert i E) + 22 = r (Eᶜ.erase i) + (E.card + 1) := by
    simpa only [Finset.compl_insert, Finset.card_insert_of_notMem hi] using
      c22Actual_centralRank_add_order_eq_compl_add_card q (insert i E)
  constructor
  · intro hFlat i hi
    have hi' := Finset.mem_compl.mp hi
    have hStrict := hFlat i hi'
    have hDel : r (Eᶜ.erase i) ≤ r Eᶜ :=
      Submodule.finrank_mono (labelledSpan_mono ℂ D.form (Finset.erase_subset i Eᶜ))
    have hStep := hInsert i hi'
    omega
  · intro hNoColoop i hi
    have hDel := hNoColoop i (Finset.mem_compl.mpr hi)
    have hStep := hInsert i hi
    omega

theorem c22Actual_rankFlat_noColoop_compl_iff (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) :
    (IsLabelRankFlat (c22PhysicalProjectiveDecone q).centralRank Eᶜ ∧
      C22CentralRankNoColoop q Eᶜ) ↔
    (IsLabelRankFlat (c22PhysicalProjectiveDecone q).centralRank E ∧
      C22CentralRankNoColoop q E) := by
  have hOrig := c22Actual_rankFlat_iff_compl_noColoop q E
  have hCompl : IsLabelRankFlat (c22PhysicalProjectiveDecone q).centralRank Eᶜ ↔
      C22CentralRankNoColoop q E := by
    simpa only [compl_compl] using c22Actual_rankFlat_iff_compl_noColoop q Eᶜ
  exact ⟨fun h => ⟨hOrig.mpr h.2, hCompl.mp h.1⟩,
    fun h => ⟨hCompl.mpr h.2, hOrig.mp h.1⟩⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
