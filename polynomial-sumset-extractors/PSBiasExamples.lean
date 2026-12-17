module

public import PolynomialSums
import PSBiasMaximum
import PSBiasReveal
import PSFourier

/-! Maximum bias and joint distance for the first of two independent fair bits. -/

public section
noncomputable section
open Classical
namespace PolynomialSums.Examples

private def fairBit : Law 1 where
  mass _ := 1 / 2
  nonneg _ := by norm_num
  total := by norm_num

private theorem fair_entropy : fairBit.MinEntropyAtLeast 1 := by
  intro x
  norm_num [fairBit]

private theorem bias_le_one {p q : Law 1} {u v : V 1 → ℂ} (h : BiasInputs 1 p q u v) :
    weightedBias p q u v (fun x _ => x 0) ≤ 1 := by
  obtain ⟨_, _, hu, hv⟩ := h
  unfold weightedBias
  calc
    _ ≤ ∑ x, ∑ y, p.mass x * q.mass y := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_))
      simp only [Complex.norm_mul, Complex.norm_of_nonneg (p.nonneg x),
        Complex.norm_of_nonneg (q.nonneg y), norm_bitSign, mul_one]
      rw [mul_assoc _ ‖u x‖]
      exact mul_le_of_le_one_right (mul_nonneg (p.nonneg x) (q.nonneg y))
        ((mul_le_of_le_one_right (norm_nonneg _) (hv y)).trans (hu x))
    _ = 1 := by simp only [← Finset.mul_sum, q.total, mul_one, p.total]

private theorem sign_bias :
    weightedBias fairBit fairBit (fun x => bitSign (x 0)) 1 (fun x _ => x 0) = 1 := by
  have cancel (a : F) : (bitSign a : ℂ) * bitSign a = 1 := by
    unfold bitSign
    split <;> simp
  simp only [weightedBias, Pi.one_apply, mul_one, mul_assoc, cancel]
  norm_num [fairBit, Complex.norm_def]

/-- At full entropy on one bit the first coordinate has maximum weighted bias one. -/
theorem bias_attained_applied :
    let H (x _ : V 1) := x 0
    ∃ (p q : Law 1) (u v : V 1 → ℂ), BiasInputs 1 p q u v ∧
      weightedBias p q u v H = 1 ∧
      (∀ (a b : Law 1) (r s : V 1 → ℂ), BiasInputs 1 a b r s →
        weightedBias a b r s H ≤ weightedBias p q u v H) := by
  intro H
  obtain ⟨p, q, u, v, inputs, best⟩ := bias_attained 1 1 le_rfl H
  have bound := best fairBit fairBit (fun x => bitSign (x 0)) 1
    ⟨fair_entropy, fair_entropy, fun x => (norm_bitSign (x 0)).le,
      fun _ => (Complex.norm_of_nonneg zero_le_one).le⟩
  exact ⟨p, q, u, v, inputs, le_antisymm (bias_le_one inputs) (sign_bias.ge.trans bound), best⟩

private theorem first_distance : jointTV fairBit fairBit (fun x _ => x) = 1 / 2 := by
  have entry (x z : V 1) :
      |(∑ y, if x = z then fairBit.mass x * fairBit.mass y else 0) - fairBit.mass x / 2| =
        1 / 4 := by
    by_cases h : x = z <;> norm_num [h, fairBit]
  simp only [jointTV, pow_one, entry]
  norm_num

/-- Copying the first bit gives joint distance one half when it is revealed and zero
when the second bit is revealed. The weights from the reveal bound attain bias one. -/
theorem bias_revealed_applied :
    ∃ p : Law 1, (∀ x, p.mass x = 1 / 2) ∧
      jointTV p p (fun x _ => x) = 1 / 2 ∧ jointTV p p (fun _ x => x) = 0 ∧
      ∃ (u v : V 1 → ℂ), BiasInputs 1 p p u v ∧
        weightedBias p p u v (fun x _ => x 0) = 1 := by
  have second : jointTV fairBit fairBit (fun _ x => x) = 0 := by
    norm_num [jointTV, fairBit]
  obtain ⟨u, v, hu, hv, bound⟩ := bias_revealed 1 fairBit fairBit (fun x _ => x 0)
  have inputs : BiasInputs 1 fairBit fairBit u v := ⟨fair_entropy, fair_entropy, hu, hv⟩
  refine ⟨fairBit, fun _ => rfl, first_distance, second, u, v, inputs,
    le_antisymm (bias_le_one inputs) ?_⟩
  have copy : (fun (x _ : V 1) (_ : Fin 1) => x 0) = fun x _ => x :=
    funext fun x => funext fun _ => funext fun i => congrArg x (Subsingleton.elim 0 i)
  refine le_trans ?_ bound
  rw [copy, first_distance, second]
  norm_num

end PolynomialSums.Examples
