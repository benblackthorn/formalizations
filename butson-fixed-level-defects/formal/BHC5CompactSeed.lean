module

public import BHC5AxesSlice
public import BHC5SeedLetters
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Topology.MetricSpace.ProperSpace

public section

/-! The actual cyclic and all-units matrix groups. Compactness is
proved in the finite Hilbert–Schmidt sphere, not postulated for an
unspecified ambient group. The sign, common gauge and unitary row law
are inherited by the same generated subgroup, before using a chart. -/

noncomputable section
open Set BHP3Rect BHT4Block.Physical
open scoped Matrix.Norms.Operator
namespace Butson.SheetMeasure.LocalVolume.Hilbert

/-- Constant phase vector fixed by the seed representation. -/
def marker : Site → ℂ := Function.const Site 1

theorem marker_ne : ∃ i, marker i ≠ 0 := ⟨((false,0),(false,0)), one_ne_zero⟩

/-- The subgroup acts unitarily, fixes the constant vector and has determinant in `{1,-1}`. -/
@[expose] def Regular (H : Subgroup Full) : Prop :=
  ∀ g ∈ H, phaseRep g * (phaseRep g).conjTranspose = 1 ∧
    (phaseRep g).mulVec marker = marker ∧
    (phaseRep g).det ∈ ({1, -1} : Set ℂ)

theorem literal_gen (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) (u : Fˣ) :
    phaseRep (gen ζ hζ u) = literal (Integral.powers ζ hζ.pow_eq_one)
      (10 : ℂ)⁻¹ (u : F) := by
  apply Matrix.ext
  intro i j
  exact gen_val ζ hζ u i j

theorem regular_G (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) : Regular (G ζ hζ) := by
  intro x hx
  let M := Matrix.of (fun _ _ : Bool × F => (1 : ℂ))
  have hm : M ∈ Butson.LinearDephase.gauge (Bool × F) ℂ := by
    refine ⟨fun _ => 1, fun _ => 0, Matrix.ext fun _ _ => ?_⟩
    exact (add_zero (1 : ℂ)).symm
  change x ∈ ((Subgroup.closure (Set.range (gen ζ hζ))).topologicalClosure : Set Full) at hx
  rw [Subgroup.topologicalClosure_coe] at hx
  have : Nontrivial F := ⟨0, 1, by decide⟩
  exact SeedLetters.word ζ hζ phaseRep embedded.continuous (gen ζ hζ) (fun t => (t : F))
    (fun t => t.ne_zero) (literal_gen ζ hζ) hm hx

theorem cyclic_sub (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) : C ζ hζ ≤ G ζ hζ := by
  unfold C G
  apply Subgroup.topologicalClosure_mono
  apply Subgroup.closure_mono
  intro x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  exact ⟨1,rfl⟩

theorem regular_C (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) : Regular (C ζ hζ) :=
  fun x hx => regular_G ζ hζ x (cyclic_sub ζ hζ hx)

theorem seed_compact {H : Subgroup Full} (hc : IsClosed (carrier H)) (hu : Regular H) :
    CompactSpace H := by
  let : FiniteDimensional ℝ Space := FiniteDimensional.trans ℝ ℂ Space
  let : ProperSpace ArraySpace := FiniteDimensional.proper ℝ _
  have comp := (isCompact_sphere (0 : ArraySpace) (10 : ℝ)).image
    unpack.toContinuousLinearEquiv.continuous
  apply isCompact_iff_compactSpace.mp
  apply embedded.isCompact_iff.mpr
  change IsCompact (carrier H)
  refine comp.of_isClosed_subset hc ?_
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨unpack.symm (phaseRep g), ?_, unpack.apply_symm_apply (phaseRep g)⟩
  rw [Metric.mem_sphere, dist_zero_right]
  have e : ‖unpack.symm (phaseRep g)‖ ^ 2 = (100 : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    change (∑ i : Site, ∑ j : Site, ‖phaseRep g i j‖ ^ 2) = (100 : ℝ)
    simp only [unitary_rows (hu g hg).1, Finset.sum_const, Finset.card_univ,
      show Fintype.card Site = 100 by decide, nsmul_eq_mul]
    norm_num
  nlinarith [norm_nonneg (unpack.symm (phaseRep g))]

theorem lift_compact {P : Type*} [Group P] [TopologicalSpace P] [Finite P]
    {H : Subgroup Full} [CompactSpace H] {L : Subgroup (Full × P)}
    (closed : IsClosed (L : Set (Full × P))) (image : L.map (MonoidHom.fst Full P) = H) :
    CompactSpace L := by
  have a : IsCompact (H : Set Full) := isCompact_iff_compactSpace.mpr inferInstance
  have b : IsCompact (Set.univ : Set P) := Set.finite_univ.isCompact
  apply isCompact_iff_compactSpace.mp
  refine (a.prod b).of_isClosed_subset closed ?_
  intro x hx
  refine ⟨?_, Set.mem_univ _⟩
  rw [← image]
  exact Subgroup.mem_map.mpr ⟨x, hx, rfl⟩

end Butson.SheetMeasure.LocalVolume.Hilbert
end
