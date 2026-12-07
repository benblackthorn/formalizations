/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.LatticePoints
public import HadamardCount.LatticePoints.WeaklyStableGram
public import HadamardCount.LatticePoints.Gaussian.GramCovolume

/-!
# Definition 2.1: D-weakly stable lattices

Proofs about `WeaklyStable D L`, Definition 2.1: `D > 0`, and every nonzero sublattice of
`L` has covolume, in its own real span, at least `D` to the power of its rank. The
Gram-determinant form `WeaklyStableGram D L` is equivalent to it
(`weaklyStableGram_iff_weaklyStable`), and so is `D > 0` together with the covolume form
`CovolumeLowerBound L D` that the proofs use. For `D > 0`, `L` is `D`-weakly stable
if and only if `D⁻¹L` is weakly stable (Definition 2.1, `weaklyStable_iff_scale_inv`).
-/

public section

noncomputable section
open Module MeasureTheory

namespace HadamardCount.LatticePoints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Definition 2.1 is equivalent to its Gram-determinant form. -/
theorem weaklyStableGram_iff_weaklyStable : WeaklyStableGramIffWeaklyStable := by
  intro E _ _ _ D L
  classical
  rw [weaklyStableGram_iff_covolumeLowerBound]
  constructor
  · rintro ⟨hD, h⟩
    refine ⟨hD, ?_⟩
    intro V Y _ _ hr hy
    let : MeasurableSpace V := borel _
    have : BorelSpace V := ⟨rfl⟩
    let ι := Free.ChooseBasisIndex ℤ Y
    let bZ := (Free.chooseBasis ℤ Y).reindex (Fintype.equivFin ι)
    let b := bZ.ofZLatticeBasis ℝ
    have hfin : finrank ℝ V = Fintype.card ι := by
      simpa only [Fintype.card_fin] using finrank_eq_card_basis b
    have heq : finrank ℤ Y = Fintype.card ι := (ZLattice.rank ℝ Y).trans hfin
    have hb (i : Fin (Fintype.card ι)) : ((b i : V) : E) ∈ L := by
      simpa only [b, Basis.ofZLatticeBasis_apply] using hy (bZ i)
    have hvol : covolumeInSpan V Y = subspaceCovolume V b :=
      ZLattice.covolume_eq_measure_fundamentalDomain Y volume
        (ZLattice.isAddFundamentalDomain bZ volume)
    have hvol0 : 0 ≤ covolumeInSpan V Y :=
      (ZLattice.covolume_pos Y volume).le
    refine (Real.le_rpow_inv_iff_of_pos hD.le hvol0 (by exact_mod_cast hr)).mpr ?_
    rw [hvol, heq, Real.rpow_natCast]
    exact h V (Fintype.card ι) b hb
  · rintro ⟨hD, h⟩
    refine ⟨hD, fun V k b hb => ?_⟩
    let : MeasurableSpace V := borel _
    have : BorelSpace V := ⟨rfl⟩
    by_cases hk : k = 0
    · subst k
      change 1 ≤ volume.real (ZSpan.fundamentalDomain b)
      obtain ⟨hs, hpos⟩ := basis_gram_det_eq_covolume_sq b
      have hdet : (Matrix.gram ℝ b).det = 1 := Matrix.det_isEmpty
      rw [hdet] at hs
      nlinarith
    let Y := Submodule.span ℤ (Set.range b)
    have hfin : finrank ℝ V = k := by
      simpa only [Fintype.card_fin] using finrank_eq_card_basis b
    have heq : finrank ℤ Y = k := (ZLattice.rank ℝ Y).trans hfin
    have hY : Y ≤ L.comap (V.subtype.restrictScalars ℤ) :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hb i)
    have hr : 0 < finrank ℤ Y := heq.symm ▸ Nat.pos_of_ne_zero hk
    have hvol : covolumeInSpan V Y = subspaceCovolume V b :=
      ZLattice.covolume_eq_measure_fundamentalDomain Y volume
        (ZSpan.isAddFundamentalDomain b volume)
    have hvol0 : 0 ≤ covolumeInSpan V Y :=
      (ZLattice.covolume_pos Y volume).le
    have H := (Real.le_rpow_inv_iff_of_pos hD.le hvol0 (by exact_mod_cast hr)).mp
      (h V Y hr (fun y => hY y.property))
    rwa [hvol, heq, Real.rpow_natCast] at H

/-- The scaling in Definition 2.1: for `D > 0`, `L` is `D`-weakly stable if and only if
`D⁻¹L` is weakly stable. -/
theorem weaklyStable_iff_scale_inv : WeaklyStableIffScaleInv := by
  intro E _ _ _ D hD L
  exact (weaklyStableGram_iff_weaklyStable D L).symm.trans
    ((weaklyStableGram_iff_scale_inv hD L).trans
    (weaklyStableGram_iff_weaklyStable 1 (scaleLattice D⁻¹ L)))

end HadamardCount.LatticePoints
