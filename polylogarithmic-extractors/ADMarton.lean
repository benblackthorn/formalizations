module

-- Extract from Approximate Duality, abridged for this project. See PROVENANCE.md.

public import ApproximateDuality
import ADTupleStep
import PFR.TorsionEndgame

/-! # The bounded-torsion entropy estimate (2.1)

The PFR project proves the distance bound with factor `64 q³`. Its projection and
entropy difference bounds each cost a factor of two. We use the difference
convention throughout and convert natural logarithms to bits.
-/

noncomputable section
namespace ApproximateDuality.PFRBridge
open MeasureTheory ProbabilityTheory Tuple

variable {Ω β : Type} [Fintype Ω] [MeasurableSpace Ω]

/-- The discrete measure with the given masses. -/
def lawMeasure (p : Law Ω) : Measure Ω :=
  ∑ x, ENNReal.ofReal (p.mass x) • Measure.dirac x

scoped instance (p : Law Ω) : IsProbabilityMeasure (lawMeasure p) where
  measure_univ := by
    simp only [lawMeasure, sum_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => p.nonneg i), p.total, ENNReal.ofReal_one]

variable [MeasurableSingletonClass Ω]

private theorem lawMeasure_singleton (p : Law Ω) (x : Ω) :
    lawMeasure p {x} = ENNReal.ofReal (p.mass x) := by
  classical
  simp [lawMeasure, Set.indicator, smul_eq_mul, mul_ite]

private theorem lawMeasure_map [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : Law Ω) (X : Ω → β) : (lawMeasure p).map X = lawMeasure (p.map X) := by
  classical
  apply Measure.ext_of_singleton
  intro y
  rw [lawMeasure_singleton, Measure.map_apply Measurable.of_discrete (measurableSet_singleton y),
    show (p.map X).mass y = prob p X y from (prob_eq_pmass p X y).symm,
    prob, ENNReal.ofReal_sum_of_nonneg (fun i _ => by split <;> simp [p.nonneg i])]
  unfold lawMeasure
  rw [sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : X x = y
  · simp [smul_eq_mul, h]
  · simp [Measure.dirac_apply, Set.indicator, smul_eq_mul, h, Ne.symm h]

private theorem lawMeasure_prod (p : Law Ω) :
    (lawMeasure p).prod (lawMeasure p) = lawMeasure (p.prod p) := by
  apply Measure.ext_of_singleton
  rintro ⟨x, y⟩
  rw [lawMeasure_singleton, Law.prod_mass, ← Set.singleton_prod_singleton,
    Measure.prod_prod, lawMeasure_singleton, lawMeasure_singleton, ENNReal.ofReal_mul (p.nonneg x)]

/-- Entropy in nats equals the finite-law entropy in bits times the natural logarithm of two. -/
theorem entropy_eq [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : Law Ω) (X : Ω → β) :
    entropy X (lawMeasure p) = Real.log 2 * ent p X := by
  let := Fintype.ofFinite β
  have h : ent p X = ent (p.map X) id := ent_eq_map p X
  rw [entropy_eq_sum, lawMeasure_map, tsum_fintype, h, ent_id, mul_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Measure.real, lawMeasure_singleton, ENNReal.toReal_ofReal ((p.map X).nonneg y),
    Real.negMulLog, bits, mul_left_comm, mul_div_cancel₀ _ log_two_pos'.ne', neg_mul]

/-- The product in PFR's self-distance uses two independent draws of the same law. -/
theorem rdist_eq [AddCommGroup Ω] (p : Law Ω) :
    rdist id id (lawMeasure p) (lawMeasure p) =
      Real.log 2 * (differenceEntropy p - quotientEntropy p ⊥) := by
  rw [rdist_def, Measure.map_id, lawMeasure_prod, entropy_eq, entropy_eq,
    ← ent_sub_eq_differenceEntropy, ← ent_id_eq_quotientEntropy]
  ring

/-- Project to the subgroup supplied by the PFR theorem and bound its order. -/
theorem projected {G : Type} [Fintype G] [AddCommGroup G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    {q : ℕ} (hq : 2 ≤ q) (ht : ∀ x : G, q • x = 0)
    (μ : Measure G) [IsProbabilityMeasure μ] :
    ∃ H : AddSubgroup G,
      entropy (QuotientAddGroup.mk' H) μ ≤ 128 * (q : ℝ)^3 * rdist id id μ μ ∧
      Real.log (Nat.card H) ≤ entropy id μ + 128 * (q : ℝ)^3 * rdist id id μ μ := by
  let : MeasureSpace G := ⟨μ⟩
  have : IsProbabilityMeasure (volume : Measure G) := ‹IsProbabilityMeasure μ›
  obtain ⟨H, Ω, mΩ, hp, U, hunif, hu, hdist⟩ :=
    dist_of_X_U_H_le hq ht (Ω := G) (X := id) measurable_id
  have hfin : Set.Finite (H : Set G) := Set.toFinite _
  have hproj := ent_of_proj_le (μ := μ) (μ' := mΩ.volume) (H := H)
    (X := id) measurable_id hu hfin hunif
  have hgap := diff_ent_le_rdist (μ := μ) (μ' := mΩ.volume) (X := id) measurable_id hu
  have hu_ent : entropy U mΩ.volume = Real.log (Nat.card H) := by
    have he := hunif.entropy_eq' hfin hu
    rw [← Nat.card_coe_set_eq] at he
    exact he
  change rdist id U μ mΩ.volume ≤ 64 * (q : ℝ)^3 * rdist id id μ μ at hdist
  refine ⟨H, ?_, ?_⟩
  · change entropy (QuotientAddGroup.mk' H) μ ≤ 2 * rdist id U μ mΩ.volume at hproj
    linarith only [hproj, hdist]
  · rw [hu_ent] at hgap
    linarith only [(abs_le.mp hgap).1, hdist]

end ApproximateDuality.PFRBridge

namespace ApproximateDuality
open MeasureTheory ProbabilityTheory PFRBridge

/-- Quantitative form of the bounded-torsion entropy theorem, with K = 128. -/
public theorem marton_128 (q : ℕ) (hq : 2 ≤ q) (G : Type) [Fintype G] [AddCommGroup G]
    (ht : ∀ x : G, q • x = 0) (p : Law G) :
    ∃ H : AddSubgroup G,
      let h := quotientEntropy p ⊥
      let cost := 128 * (q : ℝ) ^ 3 * (differenceEntropy p - h)
      quotientEntropy p H ≤ cost ∧ logSize H ≤ h + cost := by
  let : MeasurableSpace G := ⊤
  have : MeasurableSingletonClass G := ⟨fun _ => trivial⟩
  obtain ⟨H, hx, hy⟩ := projected hq ht (lawMeasure p)
  have : MeasurableSingletonClass (G ⧸ H) := ⟨fun _ => measurableSet_quotient.mpr .of_discrete⟩
  rw [rdist_eq, entropy_eq] at hx hy
  refine ⟨H, ?_⟩
  dsimp only
  rw [Tuple.quotientEntropy_eq, ← ent_id_eq_quotientEntropy]
  rw [← ent_id_eq_quotientEntropy] at hx hy
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log 2 * logSize H = Real.log (Nat.card H) := by
    rw [logSize, bits, mul_div_cancel₀ _ pos.ne']
  constructor
  · change Tuple.ent p (QuotientAddGroup.mk' H) ≤ _
    apply (mul_le_mul_iff_right₀ pos).mp
    linarith only [hx]
  · apply (mul_le_mul_iff_right₀ pos).mp
    rw [hl]
    linarith only [hy]

/-- Equation (2.1) with the same constant for all killing integers. -/
public theorem marton_holds : marton :=
  ⟨128, by norm_num, marton_128⟩

end ApproximateDuality
