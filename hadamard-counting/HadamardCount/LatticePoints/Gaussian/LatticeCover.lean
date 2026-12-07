/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.PenalizedMaximizer.PenalizedMaximizerSpanCover
public import HadamardCount.Statements.LatticePoints
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import HadamardCount.LatticePoints.Gaussian.DualWeaklyStable
import HadamardCount.LatticePoints.PenalizedMaximizer.PenalizedMaximizerTrial

/-!
# The covering radius of a lattice whose dual is weakly stable

A lattice `L` of full rank in dimension `n` whose dual is weakly stable has covering radius
at most `16√n`. The proof is by induction on the dimension. A nonzero maximizer of the
penalized Gaussian mass spans a subspace `V` of positive dimension, in which `L ∩ V` has
squared covering radius at most `spanRadiusFactor s` times the dimension of `V`. The
projection of `L` onto `Vᗮ` again has weakly stable dual. The sum of the squared
covering radii in `V` and `Vᗮ` bounds the squared covering radius of `L`.
-/

public section

noncomputable section
open Set Module MeasureTheory
open scoped InnerProductSpace
namespace HadamardCount.LatticePoints

private theorem exists_covering_subspace {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (L:Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hweak:DualWeaklyStable L) (hd:0<finrank ℝ E)
    {s:ℝ} (hs:0<s) (hscale:2*Real.pi*s^2*Real.exp 1<1/2) :
    ∃ V:Submodule ℝ E, 0<finrank ℝ V ∧
      ∀x:V,∃z:V,z∈latticeInSubspace L V ∧ ‖z+x‖^2≤spanRadiusFactor s*finrank ℝ V := by
  classical
  let e := Module.finBasis ℤ L
  let b := e.ofZLatticeBasis ℝ L
  have hL : Submodule.span ℤ (Set.range b)=L := e.ofZLatticeBasis_span ℝ _
  have hc := dualWeaklyStable_covolume b (hL.symm ▸ hweak)
  obtain ⟨B,hB,_,hbest⟩ := exists_penalized_maximizer_of_covolume b hc hd hs hscale.le
  obtain ⟨k,v,hblock⟩ := maximizer_latticeInSubspace_basis b hs B hbest
  have hV : 0<finrank ℝ (familySpan B) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hB
    exact ⟨⟨B i,Submodule.subset_span (Set.mem_range_self i)⟩,
      fun h => hi (congrArg Subtype.val h)⟩
  have hk : finrank ℝ (familySpan B)=k := by
    simpa only [Fintype.card_fin] using finrank_eq_card_basis v
  refine ⟨familySpan B,hV,?_⟩
  intro x
  obtain ⟨z,hz⟩ := maximizer_span_covers b hs B hbest v hblock (hk ▸ hV) x
  refine ⟨basisIntegerMap v.equivFunL.symm z,?_,by simpa only [hk] using hz⟩
  have hmem := hblock ▸ Set.mem_range_self (f:=fun z =>
    ((basisIntegerMap v.equivFunL.symm z:familySpan B):E)) z
  change ((basisIntegerMap v.equivFunL.symm z:familySpan B):E)∈L
  simpa only [range_basisIntegerMap,hL,SetLike.mem_coe] using hmem.1

/-- For `s > 0` with `2πe s² < 1/2`, a lattice of full rank in dimension `m` whose dual is
weakly stable has squared covering radius at most `spanRadiusFactor s · m`. The proof is
by induction on `m`. -/
theorem dualWeaklyStable_cover_sq_parameter (m:ℕ) {s:ℝ} (hs:0<s)
    (hscale:2*Real.pi*s^2*Real.exp 1<1/2) :
    ∀{E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E], finrank ℝ E=m → ∀(L:Submodule ℤ E)
      [DiscreteTopology L] [IsZLattice ℝ L], DualWeaklyStable L → ∀x:E,
      ∃z:E,z∈L ∧ ‖z+x‖^2≤spanRadiusFactor s*finrank ℝ E := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro E _ _ _ _ _ hd L _ _ hweak x
    by_cases hpos : 0<finrank ℝ E
    · obtain ⟨V,hV,hblock⟩ := exists_covering_subspace L hweak hpos hs hscale
      let c := spanRadiusFactor s
      have hnonneg : 0≤c := by dsimp [c,spanRadiusFactor]; positivity
      have hbound (u:V) : ∃z:V,
          z∈latticeInSubspace L V ∧ ‖z+u‖≤Real.sqrt (c*finrank ℝ V) := by
        obtain ⟨z,hz,hb⟩ := hblock u
        exact ⟨z,hz,Real.le_sqrt_of_sq_le hb⟩
      have : DiscreteTopology (projectedLattice L V) :=
        projectedLattice_discrete_of_subspace_cover L V _ hbound
      have : IsZLattice ℝ (projectedLattice L V) :=
        ⟨projectedLattice_spans L V (IsZLattice.span_top (K:=ℝ) (L:=L))⟩
      have hdim := V.finrank_add_finrank_orthogonal
      have hlt : finrank ℝ Vᗮ<m := by omega
      let : MeasurableSpace Vᗮ := borel _
      have : BorelSpace Vᗮ := ⟨rfl⟩
      have hproj := ih (finrank ℝ Vᗮ) hlt (E:=Vᗮ) rfl (projectedLattice L V) (hweak.project V)
      obtain ⟨z,hz,hab⟩ := cover_sq_of_subspace_projection L V _ _ hblock hproj x
      refine ⟨z,hz,hab.trans_eq ?_⟩
      rw [←mul_add,←Nat.cast_add,hdim]
    · have hd0 : finrank ℝ E=0 := Nat.eq_zero_of_not_pos hpos
      have hx0 : x=0 := by
        by_contra hn
        exact hpos (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨x,hn⟩)
      exact ⟨0,L.zero_mem,by simp [hx0,hd0]⟩

/-- A lattice `L` of full rank in dimension `n` whose dual is weakly stable has covering
radius at most `16√n`: for every `x` there is `z ∈ L` with `‖z + x‖² ≤ 256n`. -/
theorem dualWeaklyStable_cover_sq {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (L:Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hweak:DualWeaklyStable L) (x:E) :
    ∃z:E,z∈L ∧ ‖z+x‖^2 ≤ 256*finrank ℝ E := by
  have hscale : 2*Real.pi*(1/8:ℝ)^2*Real.exp 1<1/2 := by
    nlinarith [mul_lt_mul_of_pos_right Real.pi_lt_four (Real.exp_pos 1),Real.exp_one_lt_d9]
  obtain ⟨z,hz,h⟩ := dualWeaklyStable_cover_sq_parameter (finrank ℝ E) (s:=1/8)
    (by norm_num) hscale rfl L hweak x
  refine ⟨z,hz,h.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
  unfold spanRadiusFactor
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_gt_three,sq_nonneg (Real.pi-3)]

end HadamardCount.LatticePoints
