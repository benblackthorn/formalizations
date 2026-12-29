module

public import BHT1TensorStatement
public import BHC5BalanceTensor
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import BHT1TensorCoordinates
import BHT1TensorGenerators
import BHT1FixedOnes
import BHT1StrictPeak
import BHT1IndexMass
import BHC5NormalizedHaar
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

public section

namespace BHT11SwapDensity
open MeasureTheory Filter Butson.TensorScale
open Butson.SheetMeasure.LocalVolume (uniform)
open Butson.SheetMeasure.Physical (Balanced)
open BHT1TensorStatement BHT1TensorStatement.Solution
open scoped Topology

/-- In a finite faithful unitary action with a fixed vector, the normalized
    trace powers converge to the indicator of the identity. -/
private theorem finite_limit {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [Finite G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : G →* Matrix ι ι ℂ) (ca : ∀ i j, Continuous fun g => A g i j)
    (unit : ∀ x, A x ∈ unitary (Matrix ι ι ℂ))
    (fixed : ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ x, (A x).mulVec v = v)
    (faithful : Function.Injective A) :
    Tendsto (normalizedRank A) atTop (𝓝 (1 / (Nat.card G : ℝ))) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ := uniform G
  let : IsProbabilityMeasure μ := Butson.SheetMeasure.LocalVolume.probability G
  let : Measure.IsMulLeftInvariant μ := Butson.SheetMeasure.LocalVolume.left G
  let L := ((⊥ : Subgroup G) : Set G).indicator (fun _ => (1 : ℝ))
  have peak := Index.strict_peak A unit fixed faithful
  have norm (g : G) : ‖traceValue A g‖ ≤ 1 := by
    have h : ‖traceValue A g‖ ^ 2 ≤ 1 := (peak g).1
    nlinarith
  have point (g : G) : Tendsto (fun r : ℕ => (traceValue A g ^ r).re) atTop (𝓝 (L g)) := by
    by_cases hg : g = 1
    · subst g
      have nz : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
      simp only [traceValue, map_one, Matrix.trace_one, div_self nz, one_pow, Complex.one_re,
        L, Set.indicator_of_mem (Subgroup.one_mem _)]
      exact tendsto_const_nhds
    · have drop : ‖traceValue A g‖ < 1 := (norm g).lt_of_ne fun e =>
        hg ((peak g).2.mp (by rw [mass, e, one_pow]))
      have decay := tendsto_pow_atTop_nhds_zero_of_norm_lt_one drop
      rw [show L g = 0 from Set.indicator_of_notMem hg _]
      exact (Complex.continuous_re.tendsto 0).comp decay
  have meas (r : ℕ) : AEStronglyMeasurable (fun g => (traceValue A g ^ r).re) μ :=
    (Complex.continuous_re.comp ((trace_continuous A ca).pow r)).aestronglyMeasurable
  have bnd (r : ℕ) : ∀ᵐ g ∂μ, ‖(traceValue A g ^ r).re‖ ≤ (1 : ℝ) := by
    refine Eventually.of_forall fun g => ?_
    rw [Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm g)
  have limit := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := fun r g => (traceValue A g ^ r).re) (f := L)
    (fun _ => (1 : ℝ)) meas (integrable_const _) bnd (Eventually.of_forall point)
  have mass_one : (∫ g, L g ∂μ) = 1 / (Nat.card G : ℝ) := by
    unfold L
    have m : MeasurableSet ((⊥ : Subgroup G) : Set G) := measurableSet_singleton 1
    rw [integral_indicator_const _ m,
      smul_eq_mul, mul_one, Index.index_mass, Subgroup.index_bot, one_div]
  rw [mass_one] at limit
  rw [← signed_rank μ A ca]
  exact limit

/-- The full ordinary tensor defects have separate reciprocal-order limits. -/
theorem finite_densities {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {q : ℕ} [NeZero q] {ζ : ℂ} (H : Matrix I I ℂ) (hz : IsPrimitiveRoot ζ q)
    (ht : ∀ i j, H i j ^ q = 1) (hb : Balanced H)
    (finite : Finite ↥(joint q H)) :
    let G := joint q H
    let C := cyclic q H G
    Tendsto (fun r => full Complex.ofRealHom H r / (Fintype.card (I × I) : ℝ)^r)
      atTop (𝓝 (1 / (Nat.card C : ℝ))) ∧
    Tendsto (fun r => full (Rat.castHom ℂ) H r / (Fintype.card (I × I) : ℝ)^r)
      atTop (𝓝 (1 / (Nat.card G : ℝ))) := by
  rw [same_joint H hz ht hb] at finite ⊢
  dsimp only
  rw [same_cyclic H hz ht hb, same_full, same_full]
  obtain ⟨real_eq, rat_eq⟩ := Literal.ordinary_ranks H hz ht hb
  rw [real_eq, rat_eq]
  let A := Literal.action H hz ht hb
  let C := Literal.cyclic H hz ht hb
  have cont := Literal.action_continuous H hz ht hb
  have unit := Literal.action_unitary H hz ht hb
  have inj := Literal.action_faithful H hz ht hb
  have fix := Literal.fixed_vector H hz ht hb
  refine ⟨?_, finite_limit A cont unit fix inj⟩
  obtain ⟨v, nv, keep⟩ := fix
  exact finite_limit (A.comp C.subtype) (fun i j => (cont i j).comp continuous_subtypeVal)
    (fun x => unit x.val) ⟨v, nv, fun x => keep x.val⟩ (inj.comp C.subtype_injective)

end BHT11SwapDensity
