-- Modified for the Hadamard counting supplement. See PROVENANCE.md for the edits.
-- Modified for the Hadamard counting supplement. Use the shared Gaussian mass from the challenge statement.
-- Modified for the Hadamard counting supplement to resolve Lean build warnings.
/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

-- Modified for the Hadamard counting supplement. The Voronoi fundamental-domain call uses discreteness.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import ChallengeDeps
public import Submission.VoronoiMeasure
public import Submission.Commons.Lattice.PoissonSummation.lattice_psf
public import Mathlib.Algebra.Module.ZLattice.Covolume

@[expose] public section

open Module MeasureTheory Metric
open scoped Real BigOperators InnerProductSpace RealInnerProductSpace ENNReal NNReal Pointwise
set_option autoImplicit false

/-!
# Poisson summation for a lattice and its dual

The dual submodule consists of vectors with integer inner products against the primal
submodule. For a full-rank lattice, it is also the integer span of the dual basis.
The Poisson formula uses the integer-inner-product condition to give
`ρ_s(ℒ) det ℒ = sⁿ ρ_{1/s}(ℒ*)` for `s > 0`.
-/

namespace Submission.Poisson

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The dual submodule of a `ℤ`-submodule of `E` under the real inner product. -/
def dual (ℒ : Submodule ℤ E) : Submodule ℤ E where
  carrier := {x : E | ∀ y : ℒ, Commons.Lattice.PoissonSummation.IntZ ⟪x, (y : E)⟫_ℝ}
  zero_mem' := by
    intro y
    refine ⟨0, ?_⟩
    simp
  add_mem' := by
    intro x z hx hz y
    rcases hx y with ⟨kx, hkx⟩
    rcases hz y with ⟨kz, hkz⟩
    refine ⟨kx + kz, ?_⟩
    calc
      ((kx + kz : ℤ) : ℝ) = (kx : ℝ) + (kz : ℝ) := by norm_num
      _ = ⟪x, (y : E)⟫_ℝ + ⟪z, (y : E)⟫_ℝ := by rw [hkx, hkz]
      _ = ⟪x + z, (y : E)⟫_ℝ := by rw [inner_add_left]
  smul_mem' := by
    intro k x hx y
    rcases hx y with ⟨l, hl⟩
    refine ⟨k * l, ?_⟩
    have hinner : ⟪(k : ℤ) • x, (y : E)⟫_ℝ = (k : ℝ) * ⟪x, (y : E)⟫_ℝ := by
      have hz : (k : ℤ) • x = (k : ℝ) • x :=
        (Int.cast_smul_eq_zsmul (R := ℝ) (n := k) x).symm
      rw [hz]
      exact real_inner_smul_left x (y : E) (k : ℝ)
    calc
      ((k * l : ℤ) : ℝ) = (k : ℝ) * (l : ℝ) := by norm_num
      _ = (k : ℝ) * ⟪x, (y : E)⟫_ℝ := by rw [hl]
      _ = ⟪(k : ℤ) • x, (y : E)⟫_ℝ := hinner.symm

/-- Membership in the dual lattice. -/
lemma mem_dual {ℒ : Submodule ℤ E} {x : E} :
    x ∈ dual ℒ ↔ ∀ y : ℒ, Commons.Lattice.PoissonSummation.IntZ ⟪x, (y : E)⟫_ℝ := by
  rfl



section DualBasis

/-- The linear form given by taking the real inner product with a fixed left vector. -/
noncomputable def innerLeft (x : E) : E →ₗ[ℝ] ℝ where
  toFun := fun y : E => ⟪x, y⟫_ℝ
  map_add' := by intro y z; rw [inner_add_right]
  map_smul' := by intro r y; rw [inner_smul_right]; simp

/-- The real inner product, seen as a bilinear form on `E`. -/
noncomputable def innerBilin : E →ₗ[ℝ] (E →ₗ[ℝ] ℝ) where
  toFun := fun x : E => innerLeft x
  map_add' := by
    intro x1 x2
    ext y
    change ⟪x1 + x2, y⟫_ℝ = ⟪x1, y⟫_ℝ + ⟪x2, y⟫_ℝ
    rw [inner_add_left]
  map_smul' := by
    intro r x
    ext y
    change ⟪r • x, y⟫_ℝ = r • ⟪x, y⟫_ℝ
    rw [real_inner_smul_left]
    simp

@[simp] lemma innerBilin_apply (x y : E) : innerBilin x y = ⟪x, y⟫_ℝ := rfl

lemma innerBilin_separating (x : E) : (∀ y : E, innerBilin x y = 0) → x = 0 := by
  intro hx
  have hxx : ⟪x, x⟫_ℝ = 0 := by simpa using (hx x)
  have hsq : ‖x‖ ^ 2 = 0 := by
    rw [real_inner_self_eq_norm_sq] at hxx
    exact hxx
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

lemma innerBilin_nondegenerate :
    LinearMap.Nondegenerate (innerBilin : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) := by
  constructor
  · intro x hx
    exact innerBilin_separating x (fun y => by simpa using hx y)
  · intro y hy
    exact innerBilin_separating y (fun x => by
      simpa [real_inner_comm] using hy x)

/-- The `B`-dual basis of an `ℝ`-basis of `E` for the inner-product bilinear form. -/
noncomputable def innerDualBasis {ι : Type*} [DecidableEq ι] [Finite ι]
    (b : Basis ι ℝ E) : Basis ι ℝ E :=
  LinearMap.BilinForm.dualBasis innerBilin innerBilin_nondegenerate b

/-- Membership in the dual via the inner bilinear form. -/
lemma mem_dual_iff_bilin {ℒ : Submodule ℤ E} {x : E} :
    x ∈ dual ℒ ↔ x ∈ (LinearMap.BilinForm.dualSubmodule innerBilin ℒ) := by
  simp [dual, LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_one,
    Commons.Lattice.PoissonSummation.IntZ, innerBilin_apply]

/-- DUAL-BASIS THEOREM: for an `ℝ`-basis `b` of `E` whose `ℤ`-span is `ℒ`,
`dual ℒ` is the `ℤ`-span of the (inner-product) dual basis. -/
lemma dual_eq_span_dualBasis {ι : Type*} [Finite ι] [DecidableEq ι]
    (ℒ : Submodule ℤ E) (b : Basis ι ℝ E)
    (hspan : Submodule.span ℤ (Set.range b) = ℒ) :
    dual ℒ = Submodule.span ℤ (Set.range (innerDualBasis b)) := by
  have hlib := LinearMap.BilinForm.dualSubmodule_span_of_basis (R := ℤ) (S := ℝ)
    (M := E) (B := innerBilin) innerBilin_nondegenerate (b := b)
  calc
    dual ℒ = LinearMap.BilinForm.dualSubmodule innerBilin ℒ := by
      ext x
      exact mem_dual_iff_bilin (ℒ := ℒ) (x := x)
    _ = LinearMap.BilinForm.dualSubmodule innerBilin (Submodule.span ℤ (Set.range b)) := by
      rw [hspan]
    _ = Submodule.span ℤ (Set.range (LinearMap.BilinForm.dualBasis innerBilin
        innerBilin_nondegenerate b)) := hlib
    _ = Submodule.span ℤ (Set.range (innerDualBasis b)) := by
      rfl

/-- In a full-rank lattice, the dual lattice is the `ℤ`-span of the real-dual basis. -/
theorem dual_eq_span_dualBasis_of_zlattice {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (hℒ : IsZLattice ℝ ℒ) (b₀ : Basis (Fin (finrank ℤ ℒ)) ℤ ℒ) :
    dual ℒ = Submodule.span ℤ (Set.range (innerDualBasis (b₀.ofZLatticeBasis ℝ))) := by
  have hspan : Submodule.span ℤ (Set.range (b₀.ofZLatticeBasis ℝ)) = ℒ := by
    exact (b₀.ofZLatticeBasis_span ℝ)
  exact dual_eq_span_dualBasis ℒ (b₀.ofZLatticeBasis ℝ) hspan

/-- The dual of a full-rank lattice is discrete (it is the `ℤ`-span of a basis). -/
lemma dual_discreteTopology_of_zlattice {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (hℒ : IsZLattice ℝ ℒ) : DiscreteTopology (dual ℒ) := by
  classical
  have : IsZLattice ℝ ℒ := hℒ
  have : Module.Free ℤ ℒ := instModuleFree_of_discrete_submodule ℒ
  have : Module.Finite ℤ ℒ := instModuleFinite_of_discrete_submodule ℒ
  let b₀ := Module.finBasis ℤ ℒ
  have hEq : dual ℒ = Submodule.span ℤ (Set.range (innerDualBasis (b₀.ofZLatticeBasis ℝ))) := by
    exact dual_eq_span_dualBasis_of_zlattice (ℒ := ℒ) hℒ b₀
  rw [hEq]
  infer_instance

/-- The dual of a full-rank lattice spans the whole space. -/
theorem dual_span_eq_top {ℒ : Submodule ℤ E} [DiscreteTopology ℒ] (hℒ : IsZLattice ℝ ℒ) :
    Submodule.span ℝ ((dual ℒ : Submodule ℤ E) : Set E) = ⊤ := by
  classical
  have : IsZLattice ℝ ℒ := hℒ
  have : Module.Free ℤ ℒ := instModuleFree_of_discrete_submodule ℒ
  have : Module.Finite ℤ ℒ := instModuleFinite_of_discrete_submodule ℒ
  let b₀ := Module.finBasis ℤ ℒ
  have hEq : dual ℒ = Submodule.span ℤ (Set.range (innerDualBasis (b₀.ofZLatticeBasis ℝ))) := by
    exact dual_eq_span_dualBasis_of_zlattice (ℒ := ℒ) hℒ b₀
  rw [hEq]
  exact (instIsZLatticeRealSpan (innerDualBasis (b₀.ofZLatticeBasis ℝ))).span_top

/-- The dual of a full-rank lattice is itself a full-rank lattice. -/
theorem dual_isZLattice_of_zlattice {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (hℒ : IsZLattice ℝ ℒ) [DiscreteTopology (dual ℒ)] : IsZLattice ℝ (dual ℒ) := by
  refine IsZLattice.mk (span_top := ?_)
  exact dual_span_eq_top hℒ

/-- The inner product is a symmetric bilinear form. -/
lemma innerBilin_symm :
    LinearMap.BilinForm.IsSymm (innerBilin : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) := by
  constructor
  intro x y
  simp [real_inner_comm]

/-- The dual as a bilinear-form dual submodule. -/
lemma dual_eq_dualSubmodule (ℒ : Submodule ℤ E) :
    dual ℒ = LinearMap.BilinForm.dualSubmodule innerBilin ℒ := by
  ext x
  exact mem_dual_iff_bilin (ℒ := ℒ) (x := x)

/-- BIDUAL: the double dual of a full-rank lattice is itself. -/
theorem dual_dual_eq_self {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (hℒ : IsZLattice ℝ ℒ) : dual (dual ℒ) = ℒ := by
  classical
  have : IsZLattice ℝ ℒ := hℒ
  have : Module.Free ℤ ℒ := instModuleFree_of_discrete_submodule ℒ
  have : Module.Finite ℤ ℒ := instModuleFinite_of_discrete_submodule ℒ
  let b₀ := Module.finBasis ℤ ℒ
  let β := b₀.ofZLatticeBasis ℝ
  have hspan : Submodule.span ℤ (Set.range β) = ℒ := by
    dsimp [β]
    exact (b₀.ofZLatticeBasis_span ℝ)
  have hlib := LinearMap.BilinForm.dualSubmodule_dualSubmodule_of_basis (R := ℤ) (S := ℝ)
    (M := E) (B := innerBilin) innerBilin_nondegenerate innerBilin_symm (b := β)
  calc
    dual (dual ℒ) = LinearMap.BilinForm.dualSubmodule innerBilin (dual ℒ) := by
      rw [dual_eq_dualSubmodule (dual ℒ)]
    _ = LinearMap.BilinForm.dualSubmodule innerBilin
        (LinearMap.BilinForm.dualSubmodule innerBilin ℒ) := by
      rw [dual_eq_dualSubmodule ℒ]
    _ = LinearMap.BilinForm.dualSubmodule innerBilin
        (LinearMap.BilinForm.dualSubmodule innerBilin (Submodule.span ℤ (Set.range β))) := by
      rw [hspan]
    _ = Submodule.span ℤ (Set.range β) := hlib
    _ = ℒ := by rw [hspan]

end DualBasis

/-- For a square real matrix, `√(det(Bᵀ·B)) = |det B|`. -/
lemma sqrt_det_transpose_mul_eq_abs_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) : Real.sqrt ((B.transpose * B).det) = |B.det| := by
  rw [Matrix.det_mul]
  rw [Matrix.det_transpose]
  rw [← pow_two]
  exact Real.sqrt_sq_eq_abs B.det

/-- Step (1) of the covolume/determinant chain: the covolume of a full-rank lattice equals
the real volume of the fundamental domain of its real basis. -/
lemma covolume_eq_measure_fd {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (hℒ : IsZLattice ℝ ℒ) (b₀ : Basis (Fin (finrank ℤ ℒ)) ℤ ℒ) :
    ZLattice.covolume ℒ = volume.real (ZSpan.fundamentalDomain (b₀.ofZLatticeBasis ℝ)) := by
  classical
  have : IsZLattice ℝ ℒ := hℒ
  have hfund : IsAddFundamentalDomain ℒ
      (ZSpan.fundamentalDomain (b₀.ofZLatticeBasis ℝ)) (volume : Measure E) := by
    exact ZLattice.isAddFundamentalDomain (L := ℒ) b₀ (volume : Measure E)
  exact ZLattice.covolume_eq_measure_fundamentalDomain (L := ℒ) (μ := (volume : Measure E)) hfund

section CovolumeDet


/-- The coordinate matrix of the reindexed real basis in the canonical orthonormal basis of
`E = EuclideanSpace ℝ (Fin n)` equals `ReverseMinkowski.B ℒ` (columns relabelled by ρ). -/
lemma toMatrix_reindexed_eq_B {ℒ : Submodule ℤ E} [DiscreteTopology ℒ] (hℒ : IsZLattice ℝ ℒ) :
    let ρ : Fin (finrank ℤ ℒ) ≃ Fin n :=
      Equiv.cast (congrArg Fin (by rw [ZLattice.rank ℝ ℒ]; simp))
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix
        (fun j : Fin n => ((Module.finBasis ℤ ℒ).ofZLatticeBasis ℝ).reindex ρ j) =
      Matrix.reindex (Equiv.refl (Fin n)) ρ (ReverseMinkowski.B ℒ) := by
  classical
  have : IsZLattice ℝ ℒ := hℒ
  dsimp
  ext i j
  simp [Basis.toMatrix_apply, Basis.reindex_apply, ReverseMinkowski.B]

/-- The square reindexed canonical-coordinate matrix `Be := reindex refl ρ (B ℒ)` (where
`ρ : Fin (finrank ℤ ℒ) ≃ Fin n` is the rank identification) has `|det Be| = det ℒ`. -/
theorem abs_det_reindexed_eq_det {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (hℒ : IsZLattice ℝ ℒ) :
    let ρ : Fin (finrank ℤ ℒ) ≃ Fin n :=
      Equiv.cast (congrArg Fin (by rw [ZLattice.rank ℝ ℒ]; simp))
    |(Matrix.reindex (Equiv.refl (Fin n)) ρ (ReverseMinkowski.B ℒ)).det| =
      ReverseMinkowski.determinant ℒ := by
  classical
  have : IsZLattice ℝ ℒ := hℒ
  let ρ : Fin (finrank ℤ ℒ) ≃ Fin n :=
    Equiv.cast (congrArg Fin (by rw [ZLattice.rank ℝ ℒ]; simp))
  let Be : Matrix (Fin n) (Fin n) ℝ := Matrix.reindex (Equiv.refl (Fin n)) ρ (ReverseMinkowski.B ℒ)
  have hBB : (Be.transpose * Be) = Matrix.reindex ρ ρ
      ((ReverseMinkowski.B ℒ).transpose * ReverseMinkowski.B ℒ) := by
    ext i j
    simp [Be, Matrix.mul_apply, Matrix.reindex_apply]
  have hdetBB : (Be.transpose * Be).det = ((ReverseMinkowski.B ℒ).transpose * ReverseMinkowski.B ℒ).det := by
    rw [hBB, Matrix.det_reindex_self]
  have hsq : ReverseMinkowski.determinant ℒ = |Be.det| := by
    dsimp [ReverseMinkowski.determinant, Be]
    rw [← hdetBB]
    exact sqrt_det_transpose_mul_eq_abs_det Be
  exact hsq.symm

theorem covolume_eq_determinant {ℒ : Submodule ℤ E} [DiscreteTopology ℒ] (hℒ : IsZLattice ℝ ℒ) :
    ZLattice.covolume ℒ = ReverseMinkowski.determinant ℒ := by
  classical
  have : IsZLattice ℝ ℒ := hℒ
  have : Module.Free ℤ ℒ := instModuleFree_of_discrete_submodule ℒ
  have : Module.Finite ℤ ℒ := instModuleFinite_of_discrete_submodule ℒ
  let b₀ := Module.finBasis ℤ ℒ
  let β : Basis (Fin (finrank ℤ ℒ)) ℝ E := b₀.ofZLatticeBasis ℝ
  let c : OrthonormalBasis (Fin n) ℝ E := EuclideanSpace.basisFun (Fin n) ℝ
  let ρ : Fin (finrank ℤ ℒ) ≃ Fin n :=
    Equiv.cast (congrArg Fin (by rw [ZLattice.rank ℝ ℒ]; simp))
  let v : Fin n → E := fun j => β (ρ.symm j)
  let Be : Matrix (Fin n) (Fin n) ℝ := Matrix.reindex (Equiv.refl (Fin n)) ρ (ReverseMinkowski.B ℒ)
  -- covolume = volume.real (fd β)
  have hA : ZLattice.covolume ℒ = volume.real (ZSpan.fundamentalDomain β) := by
    dsimp [β]
    exact covolume_eq_measure_fd (ℒ := ℒ) hℒ b₀
  -- fd β =ᵐ parallelepiped β
  have hfd_ae : ZSpan.fundamentalDomain β =ᵐ[(volume : Measure E)] (parallelepiped β : Set E) := by
    simpa using (ZSpan.fundamentalDomain_ae_parallelepiped (b := β) (μ := (volume : Measure E)))
  have hB : volume.real (ZSpan.fundamentalDomain β) = volume.real (parallelepiped β : Set E) :=
    MeasureTheory.measureReal_congr hfd_ae
  -- parallelepiped β = parallelepiped v
  have hreidx : (fun j : Fin n => (β.reindex ρ) j) = v := by
    funext j
    dsimp [v]
    simp
  have hp_eq : (parallelepiped β : Set E) = (parallelepiped v : Set E) := by
    rw [show (parallelepiped β : Set E) = parallelepiped (fun j : Fin n => β (ρ.symm j)) by
      exact (parallelepiped_comp_equiv β ρ.symm).symm]
  -- volume (parallelepiped v) = ofReal |c.det v|, via addHaar
  have hvolEN : volume (parallelepiped v : Set E) = ENNReal.ofReal |c.toBasis.det v| := by
    have hadd := MeasureTheory.Measure.addHaar_parallelepiped (b := c.toBasis) (v := v)
    rw [OrthonormalBasis.addHaar_eq_volume c] at hadd
    exact hadd
  have hvolR : volume.real (parallelepiped v : Set E) = |c.toBasis.det v| := by
    rw [MeasureTheory.Measure.real, hvolEN]
    exact ENNReal.toReal_ofReal (abs_nonneg _)
  -- c.toMatrix v = Be
  have htmv : c.toBasis.toMatrix v = Be := by
    dsimp [Be]
    have htm := toMatrix_reindexed_eq_B (ℒ := ℒ) hℒ
    dsimp at htm
    rw [← htm]
    congr 1
    exact hreidx.symm
  -- |c.toBasis.det v| = |Be.det|
  have hdetM : |c.toBasis.det v| = |Be.det| := by
    rw [Basis.det_apply]
    rw [htmv]
  calc
    ZLattice.covolume ℒ = volume.real (ZSpan.fundamentalDomain β) := hA
    _ = volume.real (parallelepiped β : Set E) := hB
    _ = volume.real (parallelepiped v : Set E) := by rw [hp_eq]
    _ = |c.toBasis.det v| := hvolR
    _ = |Be.det| := hdetM
    _ = ReverseMinkowski.determinant ℒ := abs_det_reindexed_eq_det hℒ


/-- The real volume of the Voronoi cell equals the lattice determinant
(composition: Voronoi tiling ⇒ covolume = volume of the cell, and covolume = determinant). -/
lemma voronoi_volume_eq_det {ℒ : Submodule ℤ E} [DiscreteTopology ℒ] (hℒ : IsZLattice ℝ ℒ) :
    volume.real (Submission.Voronoi.voronoi ℒ) = ReverseMinkowski.determinant ℒ := by
  classical
  have : IsZLattice ℝ ℒ := hℒ
  have hfund : IsAddFundamentalDomain ℒ (Submission.Voronoi.voronoi ℒ) := by
    simpa using (Submission.VoronoiMeasure.isAddFundamentalDomain_voronoi (ℒ := ℒ))
  have hvol : volume.real (Submission.Voronoi.voronoi ℒ) = ZLattice.covolume ℒ := by
    exact (ZLattice.covolume_eq_measure_fundamentalDomain (L := ℒ) (μ := (volume : Measure E)) hfund).symm
  rw [hvol]
  exact covolume_eq_determinant (ℒ := ℒ) hℒ


end CovolumeDet

/-- Membership in the dual lattice, in the "∃ integer" form used by the Poisson-summation
statements in the shared commons. -/
lemma mem_dual_iff_int {ℒ : Submodule ℤ E} {w : E} :
    w ∈ dual ℒ ↔ ∀ y : ℒ, ∃ z : ℤ, (z : ℝ) = ⟪w, (y : E)⟫_ℝ := by
  rw [mem_dual]
  refine forall_congr' (fun y => ?_)
  rfl


/-- For a full-rank lattice and `s > 0`, `ρ_s(ℒ) · det ℒ = sⁿ · ρ_{1/s}(dual ℒ)`.
The proof supplies the reindexed basis matrix `Be`, with `|det Be| = determinant ℒ`,
and the integer-inner-product membership test `mem_dual_iff_int` to
`Commons.Lattice.PoissonSummation.lattice_psf`. That theorem reindexes the dual sum
using `dualLatticeEquiv`. -/
theorem rho_gamma_psf {ℒ : Submodule ℤ E} [DiscreteTopology ℒ] (hℒ : IsZLattice ℝ ℒ)
    (s : ℝ) (hs : 0 < s) :
    ReverseMinkowski.ρ s ℒ * ReverseMinkowski.determinant ℒ =
      s ^ n * ReverseMinkowski.ρ (1 / s) (dual ℒ) := by
  classical
  have : IsZLattice ℝ ℒ := hℒ
  have : Module.Free ℤ ℒ := instModuleFree_of_discrete_submodule ℒ
  have : Module.Finite ℤ ℒ := instModuleFinite_of_discrete_submodule ℒ
  have : DiscreteTopology (dual ℒ) := dual_discreteTopology_of_zlattice (ℒ := ℒ) hℒ
  let b₀ := Module.finBasis ℤ ℒ
  let ρ : Fin (finrank ℤ ℒ) ≃ Fin n :=
    Equiv.cast (congrArg Fin (by rw [ZLattice.rank ℝ ℒ]; simp))
  let b' : Basis (Fin n) ℤ ℒ := b₀.reindex ρ
  let Be : Matrix (Fin n) (Fin n) ℝ := Matrix.reindex (Equiv.refl (Fin n)) ρ (ReverseMinkowski.B ℒ)
  have hcoords : ∀ i j : Fin n, (((b' j : ℒ) : E) i) = Be i j := by
    intro i j
    dsimp [b', Be]
    rw [Basis.reindex_apply]
    rfl
  have hdet : |Be.det| = ReverseMinkowski.determinant ℒ := by
    dsimp [Be]
    exact abs_det_reindexed_eq_det (ℒ := ℒ) hℒ
  have hBene0 : Be.det ≠ 0 := by
    intro hz
    have hdetpos : 0 < ReverseMinkowski.determinant ℒ := by
      rw [← covolume_eq_determinant (ℒ := ℒ) hℒ]
      exact ZLattice.covolume_pos ℒ
    have : |Be.det| = 0 := by simp [hz]
    rw [hdet] at this
    linarith
  have hmem : ∀ w : E, w ∈ dual ℒ ↔ ∀ y : ℒ, ∃ z : ℤ, (z : ℝ) = ⟪w, (y : E)⟫_ℝ := by
    intro w
    exact mem_dual_iff_int (ℒ := ℒ)
  have hpsf := Commons.Lattice.PoissonSummation.lattice_psf (n := n) (ℒ := ℒ) (Ld := dual ℒ)
    hmem (b := b') (A := Be) hBene0 hcoords s hs
  have hdual : (∑' w : dual ℒ, Real.exp (-Real.pi * s ^ 2 * ‖(w : E)‖ ^ 2)) =
      ReverseMinkowski.ρ (1 / s) (dual ℒ) := by
    unfold ReverseMinkowski.ρ
    apply tsum_congr
    intro w
    congr 1
    field_simp [ne_of_gt hs]
    rfl
  calc
    ReverseMinkowski.ρ s ℒ * ReverseMinkowski.determinant ℒ
        = ReverseMinkowski.ρ s ℒ * |Be.det| := by rw [hdet]
    _ = (∑' y : ℒ, Real.exp (-Real.pi * ‖(y : E)‖ ^ 2 / s ^ 2)) * |Be.det| := by
        rfl
    _ = s ^ n * (∑' w : dual ℒ, Real.exp (-Real.pi * s ^ 2 * ‖(w : E)‖ ^ 2)) := hpsf
    _ = s ^ n * ReverseMinkowski.ρ (1 / s) (dual ℒ) := by rw [hdual]




end Submission.Poisson
