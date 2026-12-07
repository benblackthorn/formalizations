-- Modified for the Hadamard counting supplement to use the shared Gaussian mass.
-- Modified for the Hadamard counting supplement. Remove the induction premise from
-- `interior_minimizer_gamma_of_stable`. The call to `local_min_gamma_of_no_det_one`
-- omits the proofs that the scale is positive and that the absolute basis determinant is one.
-- The `gamma_stable_zero` call now takes only the submodule.
-- Modified for the Hadamard counting supplement to use direct proof imports.
-- Modified for the Hadamard counting supplement to resolve Lean build warnings.
-- Redundant public imports removed for the Hadamard counting supplement.
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.MainStable
public import Submission.StableBoundary
public import Submission.StableMinimizer
public import Submission.StableOpen
public import Submission.IsotropicMass
public import Submission.CoveringRadius
public import Submission.Poisson
public import Submission.Isotropic

@[expose] public section

open Module Real Matrix MeasureTheory
open Submission.QuotientLattice
open Submission.StableLattices
open scoped Real BigOperators Pointwise
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

/-!
# Voronoi Gaussian mass of stable lattices

The proof takes a global minimizer over stable lattices of fixed rank.
In the boundary case, a primitive determinant-one sublattice of positive
rank strictly below the host rank gives a stable sublattice and quotient.
The lower-rank bounds and Gaussian concentration give the bound for the
host. In the interior case, the constrained minimum yields isotropic
Gaussian position, and the isotropic mass bound applies. Strong induction
and the two low-dimensional cases give the Gaussian mass bound in every
dimension. Poisson summation supplies the corresponding lattice sum bound.
-/

namespace Submission.MainStable

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- A stable full-rank global minimizer of rank `m ≥ 2` has Voronoi Gaussian
mass at least `2/3` at scale `1/t m` if it contains no primitive
determinant-one sublattice of rank in `[1,m)`. Openness of stability
gives a local minimum among determinant-one lattices. The Gaussian
shape derivative then gives isotropic position. -/
theorem interior_minimizer_gamma_of_stable (m : ℕ) (hm : 2 ≤ m)
    (ℳ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology ℳ]
    (hStM : Submission.StableLattices.Stable ℳ) (hfinM : Module.finrank ℤ ℳ = m)
    (hmin : ∀ (ℒ₀ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) (_hDT2 : DiscreteTopology ℒ₀),
      Submission.StableLattices.Stable ℒ₀ → Module.finrank ℤ ℒ₀ = m →
      Submission.GaussianMeasure.gammaMass (1 / t m) (Submission.Voronoi.voronoi ℳ) ≤
        Submission.GaussianMeasure.gammaMass (1 / t m) (Submission.Voronoi.voronoi ℒ₀))
    (hno : ¬ ∃ (ℒ' : Submodule ℤ (EuclideanSpace ℝ (Fin m))) (_hd : DiscreteTopology ℒ'),
      ℒ' ≤ ℳ ∧ Submission.QuotientLattice.Primitive ℒ' ℳ ∧
      ReverseMinkowski.determinant ℒ' = 1 ∧ 1 ≤ Module.finrank ℤ ℒ' ∧
      Module.finrank ℤ ℒ' < m)
    :
    (2 : ℝ) / 3 ≤ Submission.GaussianMeasure.gammaMass (1 / t m)
      (Submission.Voronoi.voronoi ℳ) := by

  classical
  set s : ℝ := 1 / t m with hsdef
  have hs : 0 < s := by rw [hsdef]; exact inv_t_pos m
  have hℒ : IsZLattice ℝ ℳ := isZLattice_of_finrank (n := m) ℳ hfinM
  let b : Basis (Fin m) ℤ ℳ :=
    (Module.finBasis ℤ ℳ).reindex (Equiv.cast (congrArg Fin hfinM))
  let B₀ : Matrix (Fin m) (Fin m) ℝ := Submission.LatticeParam.basisMatrix b
  have hdetB0 : B₀.det ≠ 0 := Submission.LatticeParam.basisMatrix_det_ne_zero b
  have hlamB : Submission.LatticeParam.latticeOfMatrix B₀ = ℳ :=
    Submission.LatticeParam.latticeOfMatrix_basisMatrix b
  haveI hDTL : DiscreteTopology (Submission.LatticeParam.latticeOfMatrix B₀) := by
    rw [hlamB]; infer_instance
  have habsB0 : |B₀.det| = 1 := by
    have h1 := Submission.StableClosure.det_latticeOfMatrix_eq_abs_det B₀ hdetB0
    have h2 := Submission.Uncrossing.det_eq_of_eq
      (L₁ := Submission.LatticeParam.latticeOfMatrix B₀) (L₂ := ℳ) hlamB
    rw [← h1, h2, Submission.StableLattices.det_eq_one_of_stable hStM]
  have hStB₀ : Submission.StableLattices.Stable (Submission.LatticeParam.latticeOfMatrix B₀) :=
    Submission.Filtration.stable_of_submodule_eq hlamB hStM
  have hnoB₀ : Submission.StableOpen.NoDetOneSublattice
      (Submission.LatticeParam.latticeOfMatrix B₀) := by
    intro h
    apply hno
    rcases h with ⟨ℒ', hd, hle, hp, hdet, hr1, hrm⟩
    refine ⟨ℒ', hd, ?_, ?_, hdet, hr1, hrm⟩
    · rwa [hlamB] at hle
    · intro x
      rw [Primitive] at hp
      rw [hp x, hlamB]
  have hminB₀ : ∀ (ℒ₀ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) (_hd : DiscreteTopology ℒ₀),
      Submission.StableLattices.Stable ℒ₀ → Module.finrank ℤ ℒ₀ = m →
      Submission.GaussianMeasure.gammaMass s
        (Submission.Voronoi.voronoi (Submission.LatticeParam.latticeOfMatrix B₀)) ≤
        Submission.GaussianMeasure.gammaMass s (Submission.Voronoi.voronoi ℒ₀) := by
    intro ℒ₀ hd hSt0 hfin0
    have hgoal := hmin ℒ₀ hd hSt0 hfin0
    rw [Submission.Intrinsic.voronoi_congr _ _ hlamB]
    exact hgoal
  rcases Submission.StableOpen.local_min_gamma_of_no_det_one (m := m) s B₀ hm hdetB0
    hStB₀ hnoB₀ hminB₀ with ⟨δ₀, hδ₀pos, hbox₀⟩
  rcases Submission.IsotropicMass.mat_mul_near B₀ δ₀ hδ₀pos with ⟨δ, hδpos, hnear⟩
  have hloc : ∃ δ' : ℝ, 0 < δ' ∧ ∀ (A : Matrix (Fin m) (Fin m) ℝ), A.det ≠ 0 → |A.det| = 1 →
      (∀ j i : Fin m, |A j i - (1 : Matrix (Fin m) (Fin m) ℝ) j i| < δ') →
      Submission.GaussianMeasure.gammaMass s (Submission.Voronoi.voronoi ℳ) ≤
        Submission.GaussianMeasure.gammaMass s
          (Submission.Voronoi.voronoi (Submodule.map ((Submission.ShapeDeriv.mvec A).restrictScalars ℤ) ℳ)) := by
    refine ⟨δ, hδpos, ?_⟩
    intro A hdetA habsA hboxA
    have hdetAB : (A * B₀).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hdetA hdetB0
    have habsAB : |(A * B₀).det| = 1 := by
      rw [Matrix.det_mul, abs_mul, habsA, habsB0, one_mul]
    have hboxAB : ∀ j i : Fin m, |(A * B₀) j i - B₀ j i| < δ₀ := fun j i => hnear A hboxA j i
    have hloc0 := hbox₀ (A * B₀) hdetAB habsAB hboxAB
    have h1 : Submission.Voronoi.voronoi (Submission.LatticeParam.latticeOfMatrix B₀)
        = Submission.Voronoi.voronoi ℳ := Submission.Intrinsic.voronoi_congr _ _ hlamB
    have h2 : Submission.LatticeParam.latticeOfMatrix (A * B₀)
        = Submodule.map ((Submission.ShapeDeriv.mvec A).restrictScalars ℤ) ℳ := by
      rw [Submission.IsotropicMass.latticeOfMatrix_mul, hlamB]
    have h3 : Submission.Voronoi.voronoi (Submission.LatticeParam.latticeOfMatrix (A * B₀))
        = Submission.Voronoi.voronoi (Submodule.map ((Submission.ShapeDeriv.mvec A).restrictScalars ℤ) ℳ) :=
      Submission.Intrinsic.voronoi_congr _ _ h2
    rw [h1, h3] at hloc0
    exact hloc0
  -- geometric hypotheses for V ℳ
  have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (1 / 2) ⊆ Submission.Voronoi.voronoi ℳ :=
    Submission.StableLattices.half_ball_subset_voronoi_of_stable hStM
  have hlam : ∀ z : ℳ, z ≠ 0 → (1 / 2 : ℝ) ≤ ‖(z : EuclideanSpace ℝ (Fin m))‖ := by
    intro z hz
    have h1 := Submission.StableLattices.norm_ge_one_of_stable hStM z hz
    linarith
  have hVfin : volume (Submission.Voronoi.voronoi ℳ) ≠ ⊤ := by
    intro htop
    have hre : volume.real (Submission.Voronoi.voronoi ℳ) = 1 := by
      rw [Submission.Poisson.voronoi_volume_eq_det (ℒ := ℳ) hℒ,
        Submission.StableLattices.det_eq_one_of_stable hStM]
    rw [Measure.real, htop] at hre
    simp at hre
  let R : ℝ := ∑ i : Fin m, ‖((b i : ℳ) : EuclideanSpace ℝ (Fin m))‖
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hcell : Submission.Voronoi.voronoi ℳ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R := by
    dsimp [R]
    exact Submission.CoveringRadius.voronoi_subset_closedBall_basis ℳ hℒ b
  rcases Submission.Isotropic.secondMoment_scalar_of_local_min_scaled (ℒ := ℳ) hℒ s hs
    (1 / 2) R (by norm_num) hR0 hball hcell hlam hVfin hloc hm with ⟨α, hα⟩
  have hIso : ∃ α' : ℝ, ∀ i j : Fin m,
      Submission.ShapeDeriv.secondMoment ((1 / s) • Submission.Voronoi.voronoi ℳ) i j
        = α' * (if i = j then 1 else 0) := by
    refine ⟨α, ?_⟩
    intro i j
    have h := hα i j
    rw [Submission.Isotropic.voronoi_smulLattice (1 / s) (by positivity) ℳ] at h
    exact h
  have hvol : volume.real (Submission.Voronoi.voronoi ℳ) = 1 := by
    rw [Submission.Poisson.voronoi_volume_eq_det (ℒ := ℳ) hℒ,
      Submission.StableLattices.det_eq_one_of_stable hStM]
  have h0K : (0 : EuclideanSpace ℝ (Fin m)) ∈ Submission.Voronoi.voronoi ℳ := by
    apply hball
    rw [Metric.mem_closedBall, dist_self]
    norm_num
  have hInt : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior (Submission.Voronoi.voronoi ℳ) := by
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (1 / 2)
        ⊆ Submission.Voronoi.voronoi ℳ := fun x hx => hball (Metric.ball_subset_closedBall hx)
    have hii : Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (1 / 2)
        ⊆ interior (Submission.Voronoi.voronoi ℳ) :=
      interior_maximal hsub Metric.isOpen_ball
    exact hii (by rw [Metric.mem_ball, dist_self]; norm_num)
  have hcpt : IsCompact (Submission.Voronoi.voronoi ℳ) := by
    refine Metric.isCompact_of_isClosed_isBounded (Submission.Voronoi.voronoi_isClosed ℳ) ?_
    exact Metric.isBounded_closedBall.subset hcell
  have hsymm : (-(Submission.Voronoi.voronoi ℳ) : Set (EuclideanSpace ℝ (Fin m))) = Submission.Voronoi.voronoi ℳ := by
    ext x
    rw [Set.mem_neg]
    constructor
    · intro hx; simpa using Submission.Voronoi.voronoi_neg_mem hx
    · intro hx; exact Submission.Voronoi.voronoi_neg_mem hx
  exact Submission.IsotropicMass.isotropic_mass (m := m) (by omega)
    (K := Submission.Voronoi.voronoi ℳ)
    (Submission.Voronoi.voronoi_convex ℳ) hcpt hsymm h0K hInt hvol
    s hs (by rw [hsdef]) hIso



/-- The induction step for the Voronoi mass bound in ranks at least two.
In the boundary case, use the induction hypothesis on the stable
sublattice and quotient in their respective Euclidean coordinates. -/
theorem gamma_stable_of_two_le (m : ℕ) (hm : 2 ≤ m)
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology ℒ]
    (hSt : Submission.StableLattices.Stable ℒ) (hfin : Module.finrank ℤ ℒ = m)
    (ih : ∀ (d : ℕ), d < m → ∀ (ℒd : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
      [DiscreteTopology ℒd], Submission.StableLattices.Stable ℒd →
      Module.finrank ℤ ℒd = d →
      (2 : ℝ) / 3 ≤ Submission.GaussianMeasure.gammaMass (1 / t d)
        (Submission.Voronoi.voronoi ℒd)) :
    (2 : ℝ) / 3 ≤ Submission.GaussianMeasure.gammaMass (1 / t m)
      (Submission.Voronoi.voronoi ℒ) := by
  classical
  have hne : ∃ (ℳ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) (_hDT : DiscreteTopology ℳ),
      @Submission.StableLattices.Stable m ℳ _hDT ∧ Module.finrank ℤ ℳ = m := by
    refine ⟨ℒ, ?_, hSt, hfin⟩
    exact ‹DiscreteTopology ℒ›
  rcases Submission.StableMinimizer.exists_stable_gamma_minimizer (m := m) (1 / t m)
    (inv_t_pos m) hne with ⟨ℳ, hDTM, hStM, hfinM, hmin⟩
  haveI : DiscreteTopology ℳ := hDTM
  have hγM : (2 : ℝ) / 3 ≤ Submission.GaussianMeasure.gammaMass (1 / t m)
      (Submission.Voronoi.voronoi ℳ) := by
    by_cases hb : ∃ (ℒ' : Submodule ℤ (EuclideanSpace ℝ (Fin m))) (_hd : DiscreteTopology ℒ'),
        ℒ' ≤ ℳ ∧ Submission.QuotientLattice.Primitive ℒ' ℳ ∧
        ReverseMinkowski.determinant ℒ' = 1 ∧ 1 ≤ Module.finrank ℤ ℒ' ∧
        Module.finrank ℤ ℒ' < m
    · rcases hb with ⟨ℒ', hdL', hle, hp, hdet, hr1, hrm⟩
      haveI : DiscreteTopology ℒ' := hdL'
      exact Submission.StableBoundary.boundary_gamma_of_primitive_det_one (m := m) hm
        ℳ hStM hfinM ℒ' hle hp hdet hr1 hrm ih
    · exact interior_minimizer_gamma_of_stable m hm ℳ hStM hfinM
        (fun ℒ₀ _hDT0 hSt0 hfin0 => hmin ℒ₀ _hDT0 hSt0 hfin0) hb
  exact le_trans hγM (hmin ℒ ‹DiscreteTopology ℒ› hSt hfin)

/--
The Voronoi cell of a stable discrete full-rank lattice in dimension `m` has
Gaussian mass at least `2/3` at scale `1 / t m`. This scale is `1/20` in
dimension zero and `1/(10 (log m + 2))` in positive dimension.

`MainStable` proves the base cases `m = 0` and `m = 1`.
`gamma_stable_of_two_le` gives the induction step.
-/
theorem gamma_stable : ∀ (m : ℕ) (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    [DiscreteTopology ℒ], Submission.StableLattices.Stable ℒ →
    Module.finrank ℤ ℒ = m →
    (2 : ℝ) / 3 ≤ Submission.GaussianMeasure.gammaMass (1 / t m)
      (Submission.Voronoi.voronoi ℒ) := by
  classical
  intro m ℒ _hDT hSt hfin
  -- The proof uses strong induction on the rank.
  -- In the boundary case, the induction hypothesis applies to the sublattice and
  -- its quotient in their own Euclidean coordinates.
  let P : ℕ → Prop := fun mm : ℕ =>
    ∀ (ℒm : Submodule ℤ (EuclideanSpace ℝ (Fin mm))) [DiscreteTopology ℒm],
      Submission.StableLattices.Stable ℒm → Module.finrank ℤ ℒm = mm →
      (2 : ℝ) / 3 ≤ Submission.GaussianMeasure.gammaMass (1 / t mm)
        (Submission.Voronoi.voronoi ℒm)
  have hP : P m := by
    refine Nat.strong_induction_on m ?_
    intro mm hmm ℒm _hDTm hStm hfinm
    by_cases hm0 : mm = 0
    · subst mm
      exact gamma_stable_zero ℒm
    · by_cases hm1 : mm = 1
      · subst mm
        exact gamma_stable_one ℒm hStm
      · have hm2 : 2 ≤ mm := by omega
        exact gamma_stable_of_two_le mm hm2 ℒm hStm hfinm
          (fun d hd ℒd _hDTd hStd hfind => hmm d hd ℒd hStd hfind)
  exact hP ℒ hSt hfin

/--
The Gaussian lattice sum of a stable discrete full-rank lattice in dimension `m`
is at most `3/2` at scale `1 / t m`. This scale is `1/20` in dimension zero
and `1/(10 (log m + 2))` in positive dimension.

The bound follows from `gamma_stable` by Poisson summation.
-/
theorem RM_stable (m : ℕ) (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    [DiscreteTopology ℒ] (hSt : Submission.StableLattices.Stable ℒ)
    (hfin : Module.finrank ℤ ℒ = m) :
    ReverseMinkowski.ρ (1 / t m) ℒ ≤ 3 / 2 := by
  have hγ : (2 : ℝ) / 3 ≤ Submission.GaussianMeasure.gammaMass (1 / t m)
      (Submission.Voronoi.voronoi ℒ) := by
    exact gamma_stable m ℒ hSt hfin
  haveI hℒ : IsZLattice ℝ ℒ := isZLattice_of_finrank (n := m) ℒ hfin
  dsimp [t]
  exact Submission.VoronoiMeasure.rho_le_three_halves_of_gamma_ge (ℒ := ℒ) hℒ
    (1 / (10 * (Real.log (m : ℝ) + 2))) (inv_t_pos m) hγ

/-- The reverse Minkowski bound for a discrete full-rank lattice in every ambient
dimension `n`. Each discrete sublattice must have determinant at least one. -/
theorem theorem_1_2_large (ℒ : Submodule ℤ E) [DiscreteTopology ℒ]
    (hℒ : IsZLattice ℝ ℒ)
    (h : ∀ ℒ' (_h : ℒ' ≤ ℒ) [DiscreteTopology ℒ'], ReverseMinkowski.determinant ℒ' ≥ 1) :
    ReverseMinkowski.ρ (1 / t n) ℒ ≤ 3 / 2 := by
  classical
  let s : ℝ := 1 / t n
  have hs : 0 < s := by
    dsimp [s]
    exact inv_t_pos n
  have hdet : ∀ (M : Submodule ℤ E), [DiscreteTopology M] → M ≤ ℒ →
      (1 : ℝ) ≤ ReverseMinkowski.determinant M := by
    intro M _hMd hle
    exact h M hle
  rcases Submission.Filtration.canonical_mass_bound (ℒ := ℒ) hℒ hdet s hs with
    ⟨S, hSd, hSt, hfin, hmass⟩
  haveI : DiscreteTopology S := hSd
  have hS : ReverseMinkowski.ρ s S ≤ 3 / 2 := by
    dsimp [s]
    exact RM_stable n S hSt hfin
  exact le_trans hmass hS

end Submission.MainStable
