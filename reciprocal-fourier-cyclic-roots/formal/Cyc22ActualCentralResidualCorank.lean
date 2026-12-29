module

public import Cyc22PhysicalProjectiveDeconeAdapter
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi

public section

/-! One pointwise central/residual identity on the actual C22 labels. Restrict the selected form
span to the original complementary coordinate sites. The range is spanned by the unchanged
selected Fourier rows and the kernel is the selected coordinate space. No ranks are evaluated.
-/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Union of selected coordinate labels and selected Fourier labels. -/
@[expose] def c22SelectedTaggedLabels (I J : Finset (Fin 22)) : Finset FourierTag22 :=
  I.image (Sum.inl : Fin 22 → FourierTag22) ∪ J.image (Sum.inr : Fin 22 → FourierTag22)

theorem c22Inl_mem_selectedTaggedLabels (I J : Finset (Fin 22)) (i : Fin 22) :
    (Sum.inl i : FourierTag22) ∈ c22SelectedTaggedLabels I J ↔ i ∈ I := by
  simp [c22SelectedTaggedLabels, Finset.mem_union, Finset.mem_image]

theorem c22Inr_mem_selectedTaggedLabels (I J : Finset (Fin 22)) (j : Fin 22) :
    (Sum.inr j : FourierTag22) ∈ c22SelectedTaggedLabels I J ↔ j ∈ J := by
  simp [c22SelectedTaggedLabels, Finset.mem_union, Finset.mem_image]

/-- Ordered Fourier submatrix on specified row and column site sets. -/
@[expose] def c22OrderedFourierMinor (q : C22ProjectiveRoot) (U V : Finset (Fin 22)) :
    Matrix (↥U) (↥V) ℂ :=
  fun u v => (c22PhysicalProjectiveDecone q).coefficient (.inr u.val) v.val

theorem c22OrderedFourierMinor_entry (q : C22ProjectiveRoot) (U V : Finset (Fin 22))
    (u : ↥U) (v : ↥V) :
    c22OrderedFourierMinor q U V u v = q.val ^ (u.val.val * v.val.val) :=
  c22PhysicalProjective_fourierCoefficient q u.val v.val

private abbrev c22ResidualSites (I : Finset (Fin 22)) : Finset (Fin 22) :=
  Finset.univ \ I

private def c22SelectedFormSpan (q : C22ProjectiveRoot) (I J : Finset (Fin 22)) :
    Submodule ℂ C22ProjectiveForm :=
  labelledSpan ℂ (c22PhysicalProjectiveDecone q).form (c22SelectedTaggedLabels I J)

private def c22RestrictFormTo (V : Finset (Fin 22)) :
    C22ProjectiveForm →ₗ[ℂ] (↥V → ℂ) where
  toFun f a := f (coordinateVector a.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def c22RestrictSelectedForms (q : C22ProjectiveRoot) (I J : Finset (Fin 22)) :
    c22SelectedFormSpan q I J →ₗ[ℂ] (↥(c22ResidualSites I) → ℂ) :=
  (c22RestrictFormTo (c22ResidualSites I)).domRestrict (c22SelectedFormSpan q I J)

private theorem c22RestrictSelectedForms_range (q : C22ProjectiveRoot)
    (I J : Finset (Fin 22)) :
    LinearMap.range (c22RestrictSelectedForms q I J) =
      Submodule.span ℂ (Set.range (c22OrderedFourierMinor q J (c22ResidualSites I)).row) := by
  rw [c22RestrictSelectedForms, LinearMap.range_domRestrict, c22SelectedFormSpan,
    labelledSpan, Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨f, ⟨⟨l, hl⟩, rfl⟩, rfl⟩
    cases l with
    | inl i =>
        have hi := (c22Inl_mem_selectedTaggedLabels I J i).mp hl
        have hZero : c22RestrictFormTo (c22ResidualSites I)
            ((c22PhysicalProjectiveDecone q).form (.inl i)) = 0 := by
          funext a
          change (c22PhysicalProjectiveDecone q).coefficient (.inl i) a.val = 0
          rw [c22PhysicalProjective_coordinateCoefficient]
          exact ite_eq_right (show a.val ≠ i from fun h =>
            (Finset.mem_sdiff.mp a.property).2 (h.symm ▸ hi))
        rw [hZero]
        exact Submodule.zero_mem _
    | inr j =>
        exact Submodule.subset_span ⟨⟨j, (c22Inr_mem_selectedTaggedLabels I J j).mp hl⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine Submodule.subset_span ⟨(c22PhysicalProjectiveDecone q).form (.inr j.val), ?_, rfl⟩
    exact ⟨⟨Sum.inr j.val, (c22Inr_mem_selectedTaggedLabels I J j.val).mpr j.property⟩, rfl⟩

private theorem c22Form_ext_of_coordinateEval (f g : C22ProjectiveForm)
    (h : ∀ a : Fin 22, f (coordinateVector a) = g (coordinateVector a)) : f = g := by
  apply LinearMap.pi_ext
  intro a x
  have hs : (Pi.single a x : C22ProjectivePoint) = x • coordinateVector a := by
    funext b
    change (Pi.single a x : C22ProjectivePoint) b = x * coordinateVector a b
    by_cases hb : b = a
    · subst b
      rw [Pi.single_eq_same, coordinateVector_same, mul_one]
    · rw [Pi.single_eq_of_ne hb, coordinateVector_of_ne hb, mul_zero]
  simp only [hs, map_smul, h]

private def c22ExtendFromSelectedCoordinates (q : C22ProjectiveRoot)
    (I : Finset (Fin 22)) (x : ↥I → ℂ) : C22ProjectiveForm :=
  ∑ i : ↥I, x i • (c22PhysicalProjectiveDecone q).form (.inl i.val)

private theorem c22ExtendFromSelectedCoordinates_mem (q : C22ProjectiveRoot)
    (I J : Finset (Fin 22)) (x : ↥I → ℂ) :
    c22ExtendFromSelectedCoordinates q I x ∈ c22SelectedFormSpan q I J := by
  unfold c22ExtendFromSelectedCoordinates
  apply (c22SelectedFormSpan q I J).sum_mem
  intro i _
  apply (c22SelectedFormSpan q I J).smul_mem
  unfold c22SelectedFormSpan labelledSpan
  exact Submodule.subset_span
    ⟨⟨Sum.inl i.val, (c22Inl_mem_selectedTaggedLabels I J i.val).mpr i.property⟩, rfl⟩

private theorem c22ExtendFromSelectedCoordinates_eval (q : C22ProjectiveRoot)
    (I : Finset (Fin 22)) (x : ↥I → ℂ) (a : Fin 22) :
    c22ExtendFromSelectedCoordinates q I x (coordinateVector a) =
      if ha : a ∈ I then x ⟨a, ha⟩ else 0 := by
  rw [c22ExtendFromSelectedCoordinates, LinearMap.sum_apply]
  change (∑ i : ↥I, x i * (c22PhysicalProjectiveDecone q).coefficient (.inl i.val) a) = _
  simp only [c22PhysicalProjective_coordinateCoefficient]
  by_cases ha : a ∈ I
  · rw [dite_eq_left ha]
    let i : ↥I := ⟨a, ha⟩
    calc
      _ = x i * (if a = i.val then 1 else 0) := by
        refine Finset.sum_eq_single i ?_ ?_
        · intro j _ hji
          have hne : a ≠ j.val := fun h => hji (Subtype.ext h.symm)
          rw [ite_eq_right hne, mul_zero]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      _ = _ := by simp [i]
  · rw [dite_eq_right ha]
    apply Finset.sum_eq_zero
    intro j _
    have hne : a ≠ j.val := fun h => ha (h.symm ▸ j.property)
    rw [ite_eq_right hne, mul_zero]

private def c22ExtendToSelectedKernel (q : C22ProjectiveRoot) (I J : Finset (Fin 22))
    (x : ↥I → ℂ) : LinearMap.ker (c22RestrictSelectedForms q I J) :=
  ⟨⟨c22ExtendFromSelectedCoordinates q I x, c22ExtendFromSelectedCoordinates_mem q I J x⟩,
    LinearMap.mem_ker.mpr (by
      funext a
      change c22ExtendFromSelectedCoordinates q I x (coordinateVector a.val) = 0
      rw [c22ExtendFromSelectedCoordinates_eval, dite_eq_right (Finset.mem_sdiff.mp a.property).2])⟩

private def c22SelectedRestrictionKernelEquiv (q : C22ProjectiveRoot) (I J : Finset (Fin 22)) :
    (LinearMap.ker (c22RestrictSelectedForms q I J)) ≃ₗ[ℂ] (↥I → ℂ) where
  toFun f i := f.val.val (coordinateVector i.val)
  invFun := c22ExtendToSelectedKernel q I J
  left_inv f := by
    have hOff := LinearMap.mem_ker.mp f.property
    apply Subtype.ext
    apply Subtype.ext
    apply c22Form_ext_of_coordinateEval
    intro a
    change c22ExtendFromSelectedCoordinates q I
      (fun i : ↥I => f.val.val (coordinateVector i.val)) (coordinateVector a) = _
    rw [c22ExtendFromSelectedCoordinates_eval]
    by_cases ha : a ∈ I
    · rw [dite_eq_left ha]
    · have haV : a ∈ c22ResidualSites I :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩
      have hVan : f.val.val (coordinateVector a) = 0 :=
        congrFun hOff (⟨a, haV⟩ : ↥(c22ResidualSites I))
      rw [dite_eq_right ha, hVan]
  right_inv x := by
    funext i
    change c22ExtendFromSelectedCoordinates q I x (coordinateVector i.val) = x i
    rw [c22ExtendFromSelectedCoordinates_eval, dite_eq_left i.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Actual labelled central rank equals selected coordinate count plus the
rank of the literal complementary Fourier minor, including empty shores. -/
theorem c22CentralRank_selectedTaggedLabels (q : C22ProjectiveRoot)
    (I J : Finset (Fin 22)) :
    (c22PhysicalProjectiveDecone q).centralRank (c22SelectedTaggedLabels I J) =
      I.card + (c22OrderedFourierMinor q J (Finset.univ \ I)).rank := by
  have hKer : Module.finrank ℂ (LinearMap.ker (c22RestrictSelectedForms q I J)) = I.card := by
    calc
      _ = Module.finrank ℂ (↥I → ℂ) := (c22SelectedRestrictionKernelEquiv q I J).finrank_eq
      _ = Fintype.card ↥I := Module.finrank_pi ℂ
      _ = I.card := Fintype.card_coe I
  let : FiniteDimensional ℂ C22ProjectiveForm := by
    change FiniteDimensional ℂ (Module.Dual ℂ C22ProjectivePoint)
    infer_instance
  have h := LinearMap.finrank_range_add_finrank_ker (c22RestrictSelectedForms q I J)
  rw [c22RestrictSelectedForms_range, hKer,
    Matrix.finrank_span_range_row (c22OrderedFourierMinor q J (c22ResidualSites I))] at h
  change Module.finrank ℂ (c22SelectedFormSpan q I J) = _
  exact h.symm.trans (Nat.add_comm _ _)

/-- Corank of the original selected labels in the actual projective Euler
term is the column corank of the literal residual minor. -/
theorem c22CentralCorank_eq_residualColumnCorank (q : C22ProjectiveRoot)
    (I J : Finset (Fin 22)) :
    (22 : ℤ) - ((c22PhysicalProjectiveDecone q).centralRank (c22SelectedTaggedLabels I J) : ℤ) =
      (((Finset.univ : Finset (Fin 22)) \ I).card : ℤ) -
        ((c22OrderedFourierMinor q J (Finset.univ \ I)).rank : ℤ) := by
  have hCard : ((Finset.univ : Finset (Fin 22)) \ I).card + I.card = 22 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
  have hCardZ : (((Finset.univ : Finset (Fin 22)) \ I).card : ℤ) + (I.card : ℤ) = 22 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using congrArg (fun k : ℕ => (k : ℤ)) hCard
  rw [c22CentralRank_selectedTaggedLabels, Nat.cast_add, ← hCardZ,
    sub_add_eq_sub_sub, add_sub_cancel_right]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
