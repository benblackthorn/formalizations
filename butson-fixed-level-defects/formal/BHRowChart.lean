module

import BHC5CurveRowsPhysical

public import BHRowChartStatement

import BHRowChartAnalytic
import BHRowChartSlice
import BHRowChartVelocity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The angular derivative has three dimensions per row. Its kernel after
projection is contained in the intersection computed on the whole slice. -/

public section

namespace BHRowChart

open Module BHKarlsson BHT11Amplify
open BHPrintedPair.P8 (atFirst base)

variable {I : Type} [Fintype I] [Nonempty I] {K : Matrix I I ℂ} {F : Point → Seed}

omit [Nonempty I] in
private theorem rank_sum (V W : Submodule ℝ (Array I ℝ)) :
    finrank ℝ (V.map W.mkQ) + finrank ℝ ↥(V ⊓ W) = finrank ℝ V := by
  have e := LinearMap.finrank_range_add_finrank_ker (W.mkQ.domRestrict V)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
    (V.equivSubtypeMap _).finrank_eq, Submodule.map_comap_subtype] at e
  exact e

/-- At least two dimensions per outer row survive modulo the full rational span. -/
theorem speeds (hK : hadamard K) (hf : Chart false F) (h : Intersection K) : Speeds K F := by
  have inj := derivative_injective (I := I) hf
  have dim : finrank ℝ (LinearMap.range (derivative I F)) = 3 * Fintype.card I := by
    rw [LinearMap.finrank_range_of_inj inj]
    simp [Parameters, Point, finrank_pi_fintype, Nat.mul_comm]
  have inside := derivative_range hK hf
  rw [Speeds, Butson.SheetMeasure.CurveRows.rows_eq]
  refine ⟨derivative I F, inj, dim, derivative_entry K hf, inside, ?_⟩
  let V := LinearMap.range (derivative I F)
  let W := extend (rationalRows K)
  have le : V ⊓ W ≤ slice I ℝ ⊓ W := inf_le_inf (inside.trans inf_le_left) le_rfl
  have small : finrank ℝ ↥(V ⊓ W) ≤ Fintype.card I :=
    (Submodule.finrank_mono le).trans_eq h.2
  have e : finrank ℝ (V.map W.mkQ) + finrank ℝ ↥(V ⊓ W) = 3 * Fintype.card I :=
    (rank_sum V W).trans dim
  change 2 * Fintype.card I ≤ finrank ℝ (V.map W.mkQ)
  omega

/-- The first chart and the rational count imply the asserted row family. -/
theorem answer : claim := by
  intro F hf count I _ _ K hK
  have h := intersection hK count
  exact ⟨immersion hK hf, h, speeds hK hf h⟩

/-- The seed count follows directly from the rational generator calculation. -/
theorem count_of_straight (h : BHStraight.claim) : seedCount := by
  have ne : BHStraight.generator ≠ 0 := by
    intro e
    have one := h.1
    rw [e, Matrix.zero_apply] at one
    exact zero_ne_one one
  have eq : atFirst (Rat.castHom ℂ) base 0 =
      (Submodule.span ℚ {BHStraight.generator} : Set _) := by
    ext X
    rw [h.2.1, SetLike.mem_coe, Submodule.mem_span_singleton]
    exact exists_congr fun _ => eq_comm
  rw [seedCount, eq, Submodule.span_eq]
  exact finrank_span_singleton ne

/-- The two seed results supply a common first chart working for every outer matrix. -/
theorem of_seed_results (charts : BHKarlsson.claim) (line : BHStraight.claim) :
    ∃ F : Point → Seed, Chart false F ∧
      ∀ {J : Type} [Fintype J] [Nonempty J] (K : Matrix J J ℂ), hadamard K →
        Immersion K F ∧ Intersection K ∧ Speeds K F := by
  obtain ⟨G, hg, _⟩ := charts.2.2
  exact ⟨G false, hg false, answer (G false) (hg false) (count_of_straight line)⟩

end BHRowChart
