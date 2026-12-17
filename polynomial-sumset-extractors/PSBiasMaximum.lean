module

public import PolynomialSums
import PSExtractionSign
import Mathlib.Analysis.Complex.Basic

/-! Attainment of weighted bias on the product of capped simplices and unit disks. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n k : ℕ}

private def cappedMass (n k : ℕ) : Set (V n → ℝ) :=
  Set.Icc 0 (fun _ => (1 : ℝ) / 2 ^ k) ∩ {p | ∑ x, p x = 1}

private theorem compact_cappedMass (n k : ℕ) : IsCompact (cappedMass n k) :=
  isCompact_Icc.inter_right (isClosed_eq
    (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const)

private def massPoint (p : Law n) (hp : p.MinEntropyAtLeast k) : cappedMass n k :=
  ⟨p.mass, ⟨p.nonneg, fun x => (le_div_iff₀ (pow_pos two_pos k)).mpr (hp x)⟩, p.total⟩

private def lawOfMass (p : cappedMass n k) : Law n :=
  ⟨p.val, p.property.1.1, p.property.2⟩

private theorem entropy_lawOfMass (p : cappedMass n k) : (lawOfMass p).MinEntropyAtLeast k :=
  fun x => (le_div_iff₀ (pow_pos two_pos k)).mp (p.property.1.2 x)

private def unitWeights (n : ℕ) : Set (V n → ℂ) := {u | ∀ x, ‖u x‖ ≤ 1}

private theorem compact_unitWeights (n : ℕ) : IsCompact (unitWeights n) := by
  simpa only [unitWeights, Metric.mem_closedBall, dist_zero_right] using
    isCompact_pi_infinite (fun _ : V n => isCompact_closedBall (0 : ℂ) 1)

private abbrev BiasParameters (n k : ℕ) :=
  (cappedMass n k × cappedMass n k) × (unitWeights n × unitWeights n)

private theorem continuous_bias (k : ℕ) (H : V n → V n → F) :
    Continuous fun z : BiasParameters n k =>
      weightedBias (lawOfMass z.1.1) (lawOfMass z.1.2) z.2.1.val z.2.2.val H := by
  unfold weightedBias
  refine Continuous.norm (continuous_finsetSum _ fun x _ =>
    continuous_finsetSum _ fun y _ => ?_)
  refine (((Continuous.mul ?_ ?_).mul ?_).mul ?_).mul continuous_const
  · exact Complex.continuous_ofReal.comp ((continuous_apply x).comp continuous_fst.fst.subtypeVal)
  · exact Complex.continuous_ofReal.comp ((continuous_apply y).comp continuous_fst.snd.subtypeVal)
  · exact (continuous_apply x).comp continuous_snd.fst.subtypeVal
  · exact (continuous_apply y).comp continuous_snd.snd.subtypeVal

/-- A feasible law makes the compact parameter space nonempty. The continuous
weighted bias then has a maximum for every phase. -/
theorem bias_maximum_of_compactness
    (feasible : ∀ n k : ℕ, k ≤ n → ∃ p : Law n, p.MinEntropyAtLeast k) :
    BiasAttained := by
  intro n k hkn H
  obtain ⟨p, hp⟩ := feasible n k hkn
  let m := massPoint p hp
  let w : unitWeights n := ⟨0, fun x => by simp⟩
  let : CompactSpace (cappedMass n k) := isCompact_iff_compactSpace.mp (compact_cappedMass n k)
  let : CompactSpace (unitWeights n) := isCompact_iff_compactSpace.mp (compact_unitWeights n)
  have ne : (Set.univ : Set (BiasParameters n k)).Nonempty :=
    ⟨((m, m), (w, w)), Set.mem_univ _⟩
  obtain ⟨z, _, hmax⟩ :=
    isCompact_univ.exists_isMaxOn ne (continuous_bias k H).continuousOn
  refine ⟨lawOfMass z.1.1, lawOfMass z.1.2, z.2.1.val, z.2.2.val,
    ⟨entropy_lawOfMass z.1.1, entropy_lawOfMass z.1.2, z.2.1.property, z.2.2.property⟩, ?_⟩
  rintro c d r s ⟨hc, hd, hr, hs⟩
  exact isMaxOn_univ_iff.mp hmax ((massPoint c hc, massPoint d hd), (⟨r, hr⟩, ⟨s, hs⟩))

/-- The uniform law on the whole cube supplies feasibility even at full entropy. -/
theorem bias_attained : BiasAttained := by
  apply bias_maximum_of_compactness
  intro n k hkn
  have size : 2 ^ k ≤ (Finset.univ : Finset (V n)).card := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hkn
  obtain ⟨p, hp, _⟩ := uniform_law Finset.univ size
  exact ⟨p, hp⟩

end PolynomialSums
