module

public import PolynomialSums
import PSCodeMoments
import PSCodePivots
import PSCodeScale
import PSCodeShadow
import PSCompletionTail
import PSDifferenceProofs
import PSDirectionBlock
import PSDirectionList
import PSDirectionRestriction
import PSFurtherResults
import PSRare
import Mathlib.Algebra.Field.ZMod

/-! Quadratic bias, independent cubic derivatives, quadratic rank and affine masks. -/

public section
noncomputable section
open Classical
namespace PolynomialSums.Examples

/-- For quartics the strong argument needs bias tails for cubic completions.
For quintics the weak argument in dimension at most k³ uses the quadratic rank gain. -/
theorem section_reductions : CompletionTail 3 ∧ CodeGrowth 3 :=
  ⟨completion_tail (direction_list_tail (direction_restriction eval_shift_drop))
      direction_block 3 (by decide),
    code_growth_of_moments code_moments code_pivots code_shadow 3 (by decide)⟩

private theorem bias_scale {C : ℕ} (hC : 0 < C) :
    ∃ t : ℕ, 8 ≤ t ∧ C * 2 ≤ t ∧ C * t ≤ t ^ 2 := by
  let t := 8 * C
  exact ⟨t, by omega, by omega, (Nat.mul_le_mul_right t (by omega)).trans_eq (sq t).symm⟩

/-- The probability that some affine completion of a quadratic has absolute bias
above one quarter is at most `2^(-t)`. -/
theorem completion_bound_applied :
    ∃ t : ℕ, 8 ≤ t ∧ Rare (fun f : Coeff t 2 => BiasedCompletion 2 f) t := by
  obtain ⟨C, hC, tail⟩ := completion_bound 2 (by decide)
  obtain ⟨t, ht, hb, hq⟩ := bias_scale hC
  exact ⟨t, ht, tail t 2 t hb hq⟩

/-- On the subspace where the first two bits vanish, the probability that both
coordinate derivatives of a cubic are bad at bias one quarter is at most `2^(-2t)`. -/
theorem independent_bad_tail_applied :
    ∃ t : ℕ, 8 ≤ t ∧
      let U := (mainBits 2 t).ker
      let a := fun i : Fin 2 => Fin.append (Pi.single i (1 : F)) (0 : V t)
      Module.finrank F U = t ∧ LinearIndependent F (U.mkQ ∘ a) ∧
      Rare (fun f : Coeff (2 + t) 3 => ∀ i, BadDirection 2 f U (a i)) (2 * t) := by
  obtain ⟨C, hC, tail⟩ := independent_bad_tail 2 (by decide)
  obtain ⟨t, ht, hb, hq⟩ := bias_scale hC
  refine ⟨t, ht, ?_⟩
  intro U a
  have project_append (x : V 2) : mainBits 2 t (Fin.append x (0 : V t)) = x :=
    funext (Fin.append_left x (0 : V t))
  have dim : Module.finrank F U = t := by
    have onto : (mainBits 2 t).range = ⊤ :=
      LinearMap.range_eq_top.mpr fun x => ⟨_, project_append x⟩
    have rank := (mainBits 2 t).finrank_range_add_finrank_ker
    rw [onto, finrank_top, Module.finrank_pi, Fintype.card_fin, Module.finrank_pi,
      Fintype.card_fin] at rank
    exact Nat.add_left_cancel rank
  have independent : LinearIndependent F (U.mkQ ∘ a) := by
    apply LinearIndependent.of_comp (U.liftQ (mainBits 2 t) le_rfl)
    change LinearIndependent F (fun i : Fin 2 => mainBits 2 t (a i))
    simp only [a, project_append]
    exact Pi.linearIndependent_single_one (Fin 2) F
  exact ⟨dim, independent, tail (2 + t) t 2 2 t hb hq U a dim independent⟩

/-- Some rows of a full cube of dimension `m²` have positive linear rank and
at least `m` times that rank under quadratic evaluation. -/
theorem quadratic_rows_applied :
    ∃ m : ℕ, 100 ≤ m ∧ ∃ T : Finset (V (m ^ 2)),
      let r := spanDim (T : Set (V (m ^ 2)))
      1 ≤ r ∧ r * m ≤ spanDim (values 2 '' (T : Set (V (m ^ 2)))) := by
  obtain ⟨C, K, hC, _, rows⟩ := quadratic_rows 2 le_rfl
  let m := K + C + 100
  have large : K ≤ m ^ 2 := (show K ≤ m by omega).trans (Nat.le_self_pow (by decide) m)
  obtain ⟨T, _, pos, gain⟩ := rows (m ^ 2) (m ^ 2) large (Nat.le_self_pow (by decide) _)
    Finset.univ (cube_size (m ^ 2)).ge
  refine ⟨m, by omega, T, pos, Nat.le_of_mul_le_mul_right ?_ hC⟩
  refine (Nat.mul_le_mul_left _ (by omega : C ≤ m)).trans ?_
  rw [Nat.mul_assoc, ← sq, Nat.mul_comm _ C]
  exact gain

/-- For the first input bit, a uniform linear mask gives mean cost at most
one sixteenth under the degree-three cost bound. -/
theorem affine_mask_cost_applied :
    ∃ (s : ℕ) (hs : 1 ≤ s) (B : (V s → F) → ℝ), MaskCost s B ∧
      (uniformMean fun l : V s => B (fun w => w ⟨0, hs⟩ + l ⬝ᵥ w)) ≤
        1 / (2 : ℝ) ^ 4 := by
  obtain ⟨s, hs, B, cost, mean⟩ := affine_mask_cost 3 4 (by decide) (by decide)
  let j : Fin s := ⟨0, hs⟩
  let term : Term s 3 := ⟨{j}, by simp⟩
  let g : Coeff s 3 := Pi.single term 1
  have formula (w : V s) : eval g w = w j := by
    simp [g, eval, Pi.single_apply, term, mon]
  refine ⟨s, hs, B, cost, ?_⟩
  simpa only [formula] using mean g

end PolynomialSums.Examples
