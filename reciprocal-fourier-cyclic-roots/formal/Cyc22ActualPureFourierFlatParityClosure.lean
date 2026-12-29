module

public import Cyc22ActualPureFourierComplementaryLowSpan
public import Cyc22ActualPureFourierRelationAntipodalSupport
public import Cyc22PhysicalProjectiveCoordinateBasis
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

public section

/-! Actual C22 flat closure on a single Fourier parity. Work in the same-q span of the original
selected labels. Lift the low-restriction solution using the same coefficients on actual Fourier
labels. Outside the supported coordinate pairs, high probes agree by the common half-turn phase.
The remaining difference uses only selected coordinate forms. No width, coloop, or mixed-support
conclusion. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

private theorem c22_highProbe_eq_sameParity_phase (q : C22ProjectiveRoot)
    (s : Fin 2) (j : Fin 22) (hj : j.val % 2 = s.val) (a : Fin 11) :
    (c22PhysicalProjectiveDecone q).form (Sum.inr j) (coordinateVector (c22AntipodalHighSite a)) =
      (-1 : ℂ) ^ s.val *
        (c22PhysicalProjectiveDecone q).form (Sum.inr j)
            (coordinateVector (c22AntipodalLowSite a)) := by
  have hTwo : (-1 : ℂ) ^ (2 : ℕ) = 1 := by simp [pow_two]
  have hSign : (-1 : ℂ) ^ j.val = (-1 : ℂ) ^ s.val := by
    calc
      _ = (-1 : ℂ) ^ (j.val % 2 + 2 * (j.val / 2)) :=
        congrArg (fun n : ℕ => (-1 : ℂ) ^ n) (Nat.mod_add_div j.val 2).symm
      _ = _ := by rw [pow_add, pow_mul, hTwo, one_pow, mul_one, hj]
  change (c22PhysicalProjectiveDecone q).coefficient (Sum.inr j) (c22AntipodalHighSite a) =
    (-1 : ℂ) ^ s.val *
      (c22PhysicalProjectiveDecone q).coefficient (Sum.inr j) (c22AntipodalLowSite a)
  rw [c22PhysicalFourier_antipodal_coefficient, hSign]

private theorem c22_coordinate_probe_expansion (q : C22ProjectiveRoot) (f : C22ProjectiveForm) :
    (∑ a : Fin 22, f (coordinateVector a) •
        (c22PhysicalProjectiveDecone q).form (Sum.inl a)) = f := by
  let b := Pi.basisFun ℂ (Fin 22)
  have hB (a : Fin 22) : b a = coordinateVector a := by
    change (Pi.basisFun ℂ (Fin 22)) a = coordinateVector a
    rw [Pi.basisFun_apply]
    funext k
    by_cases h : k = a
    · subst k
      rw [Pi.single_eq_same, coordinateVector_same]
    · rw [Pi.single_eq_of_ne h, coordinateVector_of_ne h]
  have hCoord (a : Fin 22) : b.coord a = (c22PhysicalProjectiveDecone q).form (Sum.inl a) := by
    rw [c22PhysicalProjective_coordinate_is_projection q a]
    apply LinearMap.ext
    intro x
    change b.coord a x = x a
    simp [Module.Basis.coord_apply, b]
  simpa only [hB, hCoord] using b.sum_dual_apply_smul_coord f

theorem c22_form_in_selected_span_for_pureClosure (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) (i : FourierTag22) (hi : i ∈ E) :
    (c22PhysicalProjectiveDecone q).form i ∈
        labelledSpan ℂ (c22PhysicalProjectiveDecone q).form E := by
  unfold labelledSpan
  exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

/-- Every original Fourier tag of the relation's parity lies in the
selected span, even when its own coefficient in the relation is zero. -/
theorem c22Actual_sameParity_fourierForm_mem_span_of_pureRelation (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) (c : FourierTag22 → ℂ) (s : Fin 2) (hc : c ≠ 0)
    (hRel : (∑ i : FourierTag22, c i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hParity : ∀ j : Fin 22, c (Sum.inr j) ≠ 0 → j.val % 2 = s.val)
    (hSelected : ∀ i : FourierTag22, c i ≠ 0 → i ∈ E)
    (j : Fin 22) (hj : j.val % 2 = s.val) :
    (c22PhysicalProjectiveDecone q).form (Sum.inr j) ∈
      labelledSpan ℂ (c22PhysicalProjectiveDecone q).form E := by
  classical
  let D := c22PhysicalProjectiveDecone q
  let P := labelledSpan ℂ D.form E
  let S := c22ActualFourierCoeffSupport c
  let T := c22ComplementaryPairResidues c
  let v (i : ↥S) := c22LowRestrictedFourierForm q T i.val
  let f : C22ProjectiveForm := D.form (Sum.inr j)
  have hS (i : ↥S) : c (Sum.inr i.val) ≠ 0 := by
    simpa only [S, c22ActualFourierCoeffSupport, Finset.mem_filter, Finset.mem_univ, true_and]
      using i.property
  have hSurj : Function.Surjective (Fintype.linearCombination ℂ v) :=
    (span_range_eq_top_iff_surjective_fintypeLinearCombination ℂ v).mp
      (c22Actual_pureFourier_complementaryLow_span_eq_top q c s hc hRel hParity)
  obtain ⟨w, hw⟩ := hSurj (c22LowRestrictedFourierForm q T j)
  let g : C22ProjectiveForm := ∑ i : ↥S, w i • D.form (Sum.inr i.val)
  have hg : g ∈ P := by
    apply Submodule.sum_mem
    intro i _
    exact P.smul_mem _ (c22_form_in_selected_span_for_pureClosure q E _ (hSelected _ (hS i)))
  have hLowAt (a : ↥T) :
      g (coordinateVector (c22AntipodalLowSite ⟨a.val.val, ZMod.val_lt a.val⟩)) =
        f (coordinateVector (c22AntipodalLowSite ⟨a.val.val, ZMod.val_lt a.val⟩)) := by
    rw [Fintype.linearCombination_apply] at hw
    simpa only [g, f, D, v, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, c22LowRestrictedFourierForm, ProjectiveDeconeData.coefficient]
      using congrFun hw a
  have hgHigh (a : Fin 11) :
      g (coordinateVector (c22AntipodalHighSite a)) =
        (-1 : ℂ) ^ s.val * g (coordinateVector (c22AntipodalLowSite a)) := by
    simp only [g, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [c22_highProbe_eq_sameParity_phase q s i.val (hParity i.val (hS i)) a]
    exact mul_left_comm _ _ _
  have hfHigh (a : Fin 11) :
      f (coordinateVector (c22AntipodalHighSite a)) =
        (-1 : ℂ) ^ s.val * f (coordinateVector (c22AntipodalLowSite a)) :=
    c22_highProbe_eq_sameParity_phase q s j hj a
  have hPairMatch (a : Fin 11) (ha : c (Sum.inl (c22AntipodalLowSite a)) = 0) :
      g (coordinateVector (c22AntipodalLowSite a)) = f (coordinateVector (c22AntipodalLowSite a)) ∧
      g (coordinateVector (c22AntipodalHighSite a)) =
          f (coordinateVector (c22AntipodalHighSite a)) := by
    let r : ZMod 11 := (a.val : ZMod 11)
    have hFin : (⟨r.val, ZMod.val_lt r⟩ : Fin 11) = a :=
      Fin.ext (ZMod.val_natCast_of_lt a.isLt)
    have hT : r ∈ T := by
      change r ∈ (supportSites (c22AntipodalCoordinateProfile c))ᶜ
      apply Finset.mem_compl.mpr
      intro h
      have hNZ : c22AntipodalCoordinateProfile c r ≠ 0 := by
        simpa only [supportSites, Finset.mem_filter, Finset.mem_univ, true_and] using h
      apply hNZ
      unfold c22AntipodalCoordinateProfile
      rw [hFin]
      exact ha
    have hLow := hLowAt ⟨r, hT⟩
    change g (coordinateVector (c22AntipodalLowSite ⟨r.val, ZMod.val_lt r⟩)) =
      f (coordinateVector (c22AntipodalLowSite ⟨r.val, ZMod.val_lt r⟩)) at hLow
    rw [hFin] at hLow
    exact ⟨hLow, by rw [hgHigh a, hfHigh a, hLow]⟩
  have hOutside (a : Fin 22) (ha : c (Sum.inl a) = 0) :
      (f - g) (coordinateVector a) = 0 := by
    have hMatch : g (coordinateVector a) = f (coordinateVector a) := by
      by_cases hLow : a.val < 11
      · let a₀ : Fin 11 := ⟨a.val, hLow⟩
        have hSite : c22AntipodalLowSite a₀ = a := Fin.ext rfl
        rw [← hSite] at ha ⊢
        exact (hPairMatch a₀ ha).1
      · let a₀ : Fin 11 := ⟨a.val - 11, by have h := a.isLt; omega⟩
        have hSite : c22AntipodalHighSite a₀ = a := by
          apply Fin.ext
          change a.val - 11 + 11 = a.val
          omega
        rw [← hSite] at ha ⊢
        have hZero : c (Sum.inl (c22AntipodalLowSite a₀)) = 0 := by
          by_contra hn
          exact ((c22Actual_coordinate_antipodal_of_oneParity_fourierRelation
            q c s hRel hParity a₀).2.mpr hn) ha
        exact (hPairMatch a₀ hZero).2
    rw [LinearMap.sub_apply, hMatch, sub_self]
  have hDiff : f - g ∈ P := by
    rw [← c22_coordinate_probe_expansion q (f - g)]
    apply Submodule.sum_mem
    intro a _
    by_cases ha : c (Sum.inl a) = 0
    · rw [hOutside a ha, zero_smul]
      exact P.zero_mem
    · exact P.smul_mem _ (c22_form_in_selected_span_for_pureClosure q E _ (hSelected _ ha))
  change f ∈ P
  simpa only [sub_add_cancel] using P.add_mem hDiff hg

/-- Membership in the original selected label set, with no rank condition
beyond flatness and no extra assumption on its other Fourier tags. -/
theorem c22Actual_sameParity_fourierTag_mem_of_pureRelation_of_flat (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) (c : FourierTag22 → ℂ) (s : Fin 2) (hc : c ≠ 0)
    (hRel : (∑ i : FourierTag22, c i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hParity : ∀ j : Fin 22, c (Sum.inr j) ≠ 0 → j.val % 2 = s.val)
    (hSelected : ∀ i : FourierTag22, c i ≠ 0 → i ∈ E)
    (hFlat : IsLabelRankFlat (c22PhysicalProjectiveDecone q).centralRank E)
    (j : Fin 22) (hj : j.val % 2 = s.val) : Sum.inr j ∈ E := by
  classical
  let D := c22PhysicalProjectiveDecone q
  let i : FourierTag22 := Sum.inr j
  have hi : D.form i ∈ labelledSpan ℂ D.form E :=
    c22Actual_sameParity_fourierForm_mem_span_of_pureRelation q E c s hc hRel hParity hSelected j hj
  change i ∈ E
  by_contra hOut
  have hSpan : labelledSpan ℂ D.form (insert i E) = labelledSpan ℂ D.form E := by
    refine le_antisymm ?_ (labelledSpan_mono ℂ D.form (Finset.subset_insert i E))
    unfold labelledSpan
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    rcases Finset.mem_insert.mp k.property with he | he
    · change D.form k.val ∈ labelledSpan ℂ D.form E
      rw [he]
      exact hi
    · exact c22_form_in_selected_span_for_pureClosure q E k.val he
  have hRank : D.centralRank (insert i E) = D.centralRank E :=
    congrArg (fun A : Submodule ℂ C22ProjectiveForm => Module.finrank ℂ A) hSpan
  have hStep : D.centralRank E < D.centralRank (insert i E) := hFlat i hOut
  rw [hRank] at hStep
  exact (lt_irrefl _) hStep

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
