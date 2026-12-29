module

import RFT41LogPresentation
public import RFAffineRepresentative

public section

open CyclicLocalizationFragment.LogChart renaming inv_unique → same_inverse

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone

open Module LocalChart Compactness Escape

namespace Patch

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} (P : Patch L)

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem logarithmic (η : I → ℂ) (z : E) (h : I → ℂ)
    (hu : ∀ i, L i z * h i = 1) :
    form L η h = logForm L η z := by
  have hh : ∀ i, h i = (L i z)⁻¹ := fun i =>
    same_inverse (hu i) (mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one (hu i)))
  apply LinearMap.ext
  intro y
  rw [form_apply, logForm, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hh, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
  ring

omit [DecidableEq I] in
theorem root_to_original (η : I → ℂ) (ht : ∑ i, η i = 0)
    {v : P.J → ℂ} (hv : v ∈ P.Zeros η) :
    Ordinary L (P.representative v) ∧ logForm L η (P.representative v) = 0 ∧
      P.readings (P.representative v) = v := by
  obtain ⟨hu, he⟩ := (P.zero_iff η ht v).mp hv
  have h (i : I) : L i (P.representative v) * P.invs v i = 1 := by
    rw [rep_apply, hu]
  have hn : Ordinary L (P.representative v) := fun i =>
    left_ne_zero_of_mul_eq_one (h i)
  refine ⟨hn, (logarithmic η _ _ h).symm.trans he, ?_⟩
  funext i
  rcases i with k | i
  · change P.u k _ / L P.j _ = _
    rw [rep_coord, rep_gauge, div_one]
  · change L P.j _ / L i _ = P.invs v i
    rw [rep_gauge, one_div]
    exact same_inverse (mul_inv_cancel₀ (hn i)) (h i)

end Patch

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone
