-- Modified for the Hadamard counting supplement to resolve Lean build warnings.
-- Modified for the Hadamard counting supplement. `card_inter_closedBall_tendsto_general`,
-- `product_upper_bound` and `minkowski_second_upper` omit ambient nontriviality. `prod_div_pow`
-- applies at every natural denominator.
/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md.
   Public imports through removed empty modules were expanded here. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.Commons.Lattice.SuccessiveMinima.Basic
public import Submission.Commons.Lattice.SuccessiveMinima.positive
public import Submission.Commons.Lattice.Counting.lattice_count_int

@[expose] public section

namespace Commons.Lattice.Minkowski

noncomputable section
open MeasureTheory Set Metric _root_.Commons.Lattice.Module Filter
open scoped ENNReal Pointwise Topology
open Commons.Lattice.SuccessiveMinima
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

/-! # A successive-minima upper bound from lattice-point counting

Strategy (Henk, *Successive minima and lattice points*, arXiv math/0204158, §4 / intro):
the theorem follows from a lattice-point counting bound with a factor `2^(d-1)` plus an
asymptotic lattice-count limit, valid in any finite-dimensional real inner-product space.
-/




/-- Lattice points in a closed ball of radius `N` (`N : ℕ`): reindexing to the scaled lattice. -/
lemma lattice_ball_card_eq_smulSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) {N : ℕ} (hN : 1 ≤ N) :
    Nat.card {v : L // ‖(v : E)‖ ≤ N} =
      Nat.card ↑(Metric.closedBall (0 : E) 1 ∩ (N : ℝ)⁻¹ • (L : Set E)) := by
  have hc : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le zero_lt_one hN))
  have hset : Metric.closedBall (0 : E) (N : ℝ) = (N : ℝ) • Metric.closedBall (0 : E) 1 := by
    rw [smul_closedBall' hc (0 : E) 1]
    simp
  calc
    Nat.card {v : L // ‖(v : E)‖ ≤ N}
        = Nat.card {x : E // x ∈ (L : Set E) ∧ ‖x‖ ≤ N} := by
            refine Nat.card_congr ?_
            exact Equiv.subtypeSubtypeEquivSubtypeInter (fun x : E => x ∈ (L : Set E))
              (fun x => ‖x‖ ≤ N)
    _ = Nat.card {x : E // x ∈ (L : Set E) ∧ x ∈ Metric.closedBall (0 : E) (N : ℝ)} := by
            refine Nat.card_congr ?_
            refine Equiv.subtypeEquivRight (fun x => ?_)
            rw [and_congr_right_iff]
            intro hx
            exact mem_closedBall_zero_iff.symm
    _ = Nat.card ↑(Metric.closedBall (0 : E) (N : ℝ) ∩ (L : Set E)) := by
            refine Nat.card_congr ?_
            refine Equiv.subtypeEquivRight (fun x => ?_)
            rw [Set.mem_inter_iff, and_comm]
    _ = Nat.card ↑(((N : ℝ) • Metric.closedBall (0 : E) 1) ∩ (L : Set E)) := by
            refine Nat.card_congr ?_
            refine Equiv.subtypeEquivRight (fun x => ?_)
            rw [hset]
    _ = Nat.card ↑(Metric.closedBall (0 : E) 1 ∩ (N : ℝ)⁻¹ • (L : Set E)) := by
            refine Nat.card_congr ?_
            refine (Equiv.subtypeEquiv (Equiv.smulRight hc) (fun x ↦ by
                simp_rw [Set.mem_inter_iff, Equiv.smulRight_apply, Set.smul_mem_smul_set_iff₀ hc,
                  ← Set.mem_inv_smul_set_iff₀ hc])).symm

/-- The number of lattice points in the closed ball of radius `N` over `N^dim` tends to the
volume of the unit ball divided by the covolume (Riemann-sum asymptotics for lattices). -/
lemma card_inter_closedBall_tendsto_general {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    Filter.Tendsto (fun N : ℕ =>
        (Nat.card {v : L // ‖(v : E)‖ ≤ N} : ℝ) / (N : ℝ) ^ Module.finrank ℝ E)
      Filter.atTop (nhds ((volume (Metric.closedBall (0 : E) 1)).toReal /
        ZLattice.covolume L)) := by
  have hfront : volume (frontier (Metric.closedBall (0 : E) 1)) = 0 := by
    have hsub : frontier (Metric.closedBall (0 : E) 1) ⊆ Metric.sphere (0 : E) (1 : ℝ) :=
      Metric.frontier_closedBall_subset_sphere
    have hsphere : volume (Metric.sphere (0 : E) (1 : ℝ)) = 0 := by
      simpa using (MeasureTheory.Measure.addHaar_sphere_of_ne_zero volume (0 : E)
        (by norm_num : (1 : ℝ) ≠ 0))
    apply le_antisymm
    · simpa [hsphere] using (measure_mono (μ := volume) hsub)
    · simp
  have hmain := ZLattice.covolume.tendsto_card_div_pow' (E := E) L
      (s := Metric.closedBall (0 : E) 1)
      (Metric.isBounded_closedBall) (Metric.isClosed_closedBall.measurableSet) hfront
  refine Filter.Tendsto.congr' ?event (by simpa [measureReal_def] using hmain)
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  congr 1
  apply congrArg (fun k : ℕ => (k : ℝ))
  exact (lattice_ball_card_eq_smulSet (E := E) L hN).symm


/-! ## The upper bound from lattice-point counting

For a full-rank lattice of rank `d > 0` and a positive integer `N`, the number of lattice
points in the closed ball of radius `N` is bounded by
`2^(d - 1) · ∏ᵢ (⌊2N/λᵢ⌋ + 1)`. Dividing by `N^d` and using
`card_inter_closedBall_tendsto_general` gives
`∏ᵢ λᵢ · vol(B₁) ≤ 2^(2d - 1) · covol(L)`. -/

/-- `(⌊2N/x⌋₊ + 1)/N → 2/x` for `x > 0` (squeeze between `2/x` and `2/x + 1/N`). -/
lemma tendsto_floor_div_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ =>
        (((Int.floor ((2 * (N : ℝ)) / x)).toNat + 1 : ℕ) : ℝ) / (N : ℝ))
      atTop (nhds (2 / x)) := by
  classical
  let f : ℕ → ℝ := fun N => (((Int.floor ((2 * (N : ℝ)) / x)).toNat + 1 : ℕ) : ℝ) / (N : ℝ)
  let g : ℕ → ℝ := fun _ => 2 / x
  let h : ℕ → ℝ := fun N => 2 / x + (1 : ℝ) / (N : ℝ)
  have hg : Tendsto g atTop (nhds (2 / x)) := by
    simp [g]
  have hh : Tendsto h atTop (nhds (2 / x)) := by
    have hh' := (tendsto_const_nhds (x := (2 / x : ℝ))).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [h] using hh'
  have hge : ∀ᶠ N : ℕ in atTop, g N ≤ f N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    let y : ℝ := (2 * (N : ℝ)) / x
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hy : (2 / x : ℝ) = y / (N : ℝ) := by
      dsimp [y]
      field_simp [hx.ne', hNpos.ne']
    have hy0 : 0 ≤ y := by
      dsimp [y]
      exact div_nonneg (by positivity) (le_of_lt hx)
    have hqcast : (((Int.floor y).toNat + 1 : ℕ) : ℝ) = (Int.floor y : ℝ) + 1 := by
      have hf0 : 0 ≤ Int.floor y := Int.floor_nonneg.mpr hy0
      have hc : (((Int.floor y).toNat : ℕ) : ℝ) = (Int.floor y : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hf0
      rw [Nat.cast_add, Nat.cast_one, hc]
    have hylt : y < (((Int.floor y).toNat + 1 : ℕ) : ℝ) := by
      rw [hqcast]
      exact Int.lt_floor_add_one y
    have hmain : (2 / x : ℝ) < f N := by
      dsimp [f]
      rw [hy]
      have hdiv : y / (N : ℝ) < (((Int.floor y).toNat + 1 : ℕ) : ℝ) / (N : ℝ) := by
        exact div_lt_div_of_pos_right hylt hNpos
      simpa using hdiv
    exact le_of_lt hmain
  have hle : ∀ᶠ N : ℕ in atTop, f N ≤ h N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    let y : ℝ := (2 * (N : ℝ)) / x
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hy0 : 0 ≤ y := by
      dsimp [y]
      exact div_nonneg (by positivity) (le_of_lt hx)
    have hqcast : (((Int.floor y).toNat + 1 : ℕ) : ℝ) = (Int.floor y : ℝ) + 1 := by
      have hf0 : 0 ≤ Int.floor y := Int.floor_nonneg.mpr hy0
      have hc : (((Int.floor y).toNat : ℕ) : ℝ) = (Int.floor y : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hf0
      rw [Nat.cast_add, Nat.cast_one, hc]
    have hfloorle : (Int.floor y : ℝ) ≤ y := Int.floor_le y
    have hnum : (((Int.floor y).toNat + 1 : ℕ) : ℝ) ≤ y + 1 := by
      rw [hqcast]
      linarith
    dsimp [f, h]
    have hdiv : (((Int.floor ((2 * (N : ℝ)) / x)).toNat + 1 : ℕ) : ℝ) / (N : ℝ) ≤
        (y + 1) / (N : ℝ) := by
      simpa [y] using (div_le_div_of_nonneg_right hnum (le_of_lt hNpos))
    have hR : (y + 1) / (N : ℝ) = (2 / x) + (1 : ℝ) / (N : ℝ) := by
      dsimp [y]
      field_simp [hx.ne', hNpos.ne']
    rw [← hR]
    exact hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hh hge hle

/-- For positive `λᵢ`, `∏ᵢ ((⌊2N/λᵢ⌋₊ + 1)/N) → ∏ᵢ (2/λᵢ)`. -/
lemma tendsto_prodQ {d : ℕ} (lam : Fin d → ℝ) (hlam : ∀ i : Fin d, 0 < lam i) :
    Tendsto (fun N : ℕ =>
        ∏ i : Fin d, (((Int.floor ((2 * (N : ℝ)) / lam i)).toNat + 1 : ℕ) : ℝ) / (N : ℝ))
      atTop (nhds (∏ i : Fin d, 2 / lam i)) := by
  classical
  have hper : ∀ i : Fin d, Tendsto (fun N : ℕ =>
        (((Int.floor ((2 * (N : ℝ)) / lam i)).toNat + 1 : ℕ) : ℝ) / (N : ℝ))
      atTop (nhds (2 / lam i)) := fun i => tendsto_floor_div_atTop (hlam i)
  have hmain := tendsto_finsetProd (s := Finset.univ) (f := fun i : Fin d => fun N : ℕ =>
        (((Int.floor ((2 * (N : ℝ)) / lam i)).toNat + 1 : ℕ) : ℝ) / (N : ℝ))
    (a := fun i : Fin d => 2 / lam i) (fun i _ => hper i)
  simpa using hmain

/-- `(∏ aᵢ)/N^d = ∏ (aᵢ/N)` for every natural `N`, using real division in Lean,
where division by zero gives zero. -/
lemma prod_div_pow {d : ℕ} (a : Fin d → ℝ) (N : ℕ) :
    (∏ i : Fin d, a i) / (N : ℝ) ^ d = ∏ i : Fin d, (a i / (N : ℝ)) := by
  have hpow : (N : ℝ) ^ d = ∏ i : Fin d, (N : ℝ) := by
    simp [Finset.prod_const, Fintype.card_fin]
  calc
    (∏ i : Fin d, a i) / (N : ℝ) ^ d
        = (∏ i : Fin d, a i) / (∏ i : Fin d, (N : ℝ)) := by rw [hpow]
    _ = ∏ i : Fin d, (a i / (N : ℝ)) := by
        rw [Finset.prod_div_distrib]

/-- Intermediate bound: `∏λᵢ · vol(B₁) ≤ 2^(2d-1) · covol L`, from the lattice-count
bound and the ball-counting asymptotics. -/
lemma product_upper_bound {d : ℕ} (hd : 0 < d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hfin : Module.finrank ℤ L = d) :
    (∏ i : Fin d, Commons.Lattice.SuccessiveMinima.successiveMinimum L (i.val + 1)) *
        ENNReal.toReal (volume (Metric.closedBall (0 : E) 1)) ≤
      (2 : ℝ) ^ (2 * d - 1) * ZLattice.covolume L := by
  classical
  let lam : Fin d → ℝ := fun i => Commons.Lattice.SuccessiveMinima.successiveMinimum L (i.val + 1)
  have hlam_pos : ∀ i : Fin d, 0 < lam i := by
    intro i
    dsimp [lam]
    exact Commons.Lattice.SuccessiveMinima.positive L (i.val + 1) (by omega) (by rw [hfin]; omega)
  have hcov_pos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L
  have hfdim : Module.finrank ℝ E = d := by
    exact (ZLattice.rank ℝ L).symm.trans hfin
  let cN : ℕ → ℕ := fun N => Nat.card {v : L // ‖(v : E)‖ ≤ N}
  let qN : ℕ → Fin d → ℕ := fun N i => (Int.floor ((2 * (N : ℝ)) / lam i)).toNat + 1
  let f : ℕ → ℝ := fun N => (cN N : ℝ) / (N : ℝ) ^ d
  let h : ℕ → ℝ := fun N => (∏ i : Fin d, (qN N i : ℝ)) / (N : ℝ) ^ d
  let g : ℕ → ℝ := fun N => (2 : ℝ) ^ (d - 1) * h N
  let A : ℝ := ENNReal.toReal (volume (Metric.closedBall (0 : E) 1)) / ZLattice.covolume L
  let B : ℝ := (2 : ℝ) ^ (d - 1) * ∏ i : Fin d, (2 / lam i)
  have hlimf : Tendsto f atTop (nhds A) := by
    have hgen := card_inter_closedBall_tendsto_general (E := E) L
    dsimp [f, cN, A]
    simpa [hfdim] using hgen
  have hlimh : Tendsto h atTop (nhds (∏ i : Fin d, 2 / lam i)) := by
    have hQ := tendsto_prodQ lam hlam_pos
    dsimp [h, qN]
    have heq : (fun N : ℕ =>
        ∏ i : Fin d, (((Int.floor ((2 * (N : ℝ)) / lam i)).toNat + 1 : ℕ) : ℝ) / (N : ℝ))
        =ᶠ[atTop] (fun N : ℕ => (∏ i : Fin d, (((Int.floor ((2 * (N : ℝ)) / lam i)).toNat + 1 : ℕ) : ℝ)) / (N : ℝ) ^ d) := by
      refine Filter.Eventually.of_forall fun N => ?_
      exact (prod_div_pow (fun i : Fin d => (((Int.floor ((2 * (N : ℝ)) / lam i)).toNat + 1 : ℕ) : ℝ)) N).symm
    exact hQ.congr' heq
  have hlimg : Tendsto g atTop (nhds B) := by
    have hc : Tendsto (fun _ : ℕ => (2 : ℝ) ^ (d - 1)) atTop
        (nhds ((2 : ℝ) ^ (d - 1))) := tendsto_const_nhds
    dsimp [g, B]
    exact hc.mul hlimh
  have hev : ∀ᶠ N : ℕ in atTop, f N ≤ g N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hcnt : (Nat.card {v : L // ‖(v : E)‖ ≤ N} : ℕ) ≤
        2 ^ (d - 1) * ∏ i : Fin d,
          ((Int.floor ((2 * (N : ℝ)) / Commons.Lattice.SuccessiveMinima.successiveMinimum L (i.val + 1))).toNat + 1) := by
      exact Commons.Lattice.Counting.lattice_count_int (E := E) L hfin hd N hN
    have hcntR : (cN N : ℝ) ≤ (2 : ℝ) ^ (d - 1) * (∏ i : Fin d, (qN N i : ℝ)) := by
      dsimp [cN, qN, lam]
      exact_mod_cast hcnt
    have hNpow : 0 ≤ (N : ℝ) ^ d := pow_nonneg (by exact_mod_cast (Nat.zero_le N)) d
    have hdiv := div_le_div_of_nonneg_right hcntR hNpow
    dsimp [f, g, h]
    rw [mul_div_assoc] at hdiv
    exact hdiv
  have hlim := le_of_tendsto_of_tendsto hlimf hlimg hev
  have hvol : ENNReal.toReal (volume (Metric.closedBall (0 : E) 1)) ≤
      ((2 : ℝ) ^ (d - 1) * ∏ i : Fin d, (2 / lam i)) * ZLattice.covolume L := by
    dsimp [A, B] at hlim
    exact (div_le_iff₀ hcov_pos).mp hlim
  let P : ℝ := ∏ i : Fin d, lam i
  have hPpos : 0 < P := by
    dsimp [P]
    exact Finset.prod_pos (s := Finset.univ) (fun i _ => hlam_pos i)
  have hper : ∀ i : Fin d, lam i * (2 / lam i) = 2 := by
    intro i
    field_simp [ne_of_gt (hlam_pos i)]
  have hPQ : P * (∏ i : Fin d, 2 / lam i) = (2 : ℝ) ^ d := by
    dsimp [P]
    rw [← Finset.prod_mul_distrib]
    rw [show (∏ i : Fin d, lam i * (2 / lam i)) = ∏ i : Fin d, (2 : ℝ) by
      exact Finset.prod_congr rfl (fun i hi => hper i)]
    simp [Finset.prod_const, Fintype.card_fin]
  have hA_pow : (2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ d = (2 : ℝ) ^ (2 * d - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hstep1 : P * ENNReal.toReal (volume (Metric.closedBall (0 : E) 1)) ≤
      P * (((2 : ℝ) ^ (d - 1) * ∏ i : Fin d, (2 / lam i)) * ZLattice.covolume L) := by
    exact mul_le_mul_of_nonneg_left hvol (le_of_lt hPpos)
  have hstep2 : P * (((2 : ℝ) ^ (d - 1) * ∏ i : Fin d, (2 / lam i)) * ZLattice.covolume L)
      = (2 : ℝ) ^ (2 * d - 1) * ZLattice.covolume L := by
    have hmm : P * (((2 : ℝ) ^ (d - 1) * ∏ i : Fin d, (2 / lam i)) * ZLattice.covolume L)
        = ((2 : ℝ) ^ (d - 1) * (P * ∏ i : Fin d, (2 / lam i))) * ZLattice.covolume L := by
          ac_rfl
    calc
      P * (((2 : ℝ) ^ (d - 1) * ∏ i : Fin d, (2 / lam i)) * ZLattice.covolume L)
          = ((2 : ℝ) ^ (d - 1) * (P * ∏ i : Fin d, (2 / lam i))) * ZLattice.covolume L := hmm
      _ = ((2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ d) * ZLattice.covolume L := by rw [hPQ]
      _ = (2 : ℝ) ^ (2 * d - 1) * ZLattice.covolume L := by rw [hA_pow]
  exact le_trans hstep1 (le_of_eq hstep2)


/-- **Minkowski's second theorem, upper bound.** For a full-rank integer lattice `L`
of rank `d > 0` in a finite-dimensional real inner-product space, its successive
minima satisfy
`∏ᵢ λᵢ · vol(closedBall 0 1) ≤ 2^(2d) · covol(L)`.

The counting limit gives the bound with constant `2^(2d - 1)`. The displayed
inequality uses the larger constant `2^(2d)`. -/
theorem minkowski_second_upper {d : ℕ} (hd : 0 < d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hfin : Module.finrank ℤ L = d) :
    (∏ i : Fin d, Commons.Lattice.SuccessiveMinima.successiveMinimum L (i.val + 1)) *
        ENNReal.toReal (volume (Metric.closedBall (0 : E) 1)) ≤
      (2 : ℝ) ^ (2 * d) * ZLattice.covolume L := by
  have hup := product_upper_bound (E := E) (d := d) hd L hfin
  have hcov_nonneg : 0 ≤ ZLattice.covolume L := le_of_lt (ZLattice.covolume_pos L)
  have hpow : (2 : ℝ) ^ (2 * d - 1) ≤ (2 : ℝ) ^ (2 * d) := by
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 * d - 1 ≤ 2 * d)
  exact le_trans hup (mul_le_mul_of_nonneg_right hpow hcov_nonneg)

end

end Commons.Lattice.Minkowski
