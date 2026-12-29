module

public import BHRowChartStatement

import BHT11DirectDot
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Real scalar extension preserves the dimension of a rational space of
matrices. The slice is cut out by rational coordinate equations, so the
extension commutes with intersection with this slice. -/

public section

namespace BHRowChart

open Module BHT11Direct.Small

variable {I : Type}

/-- Applying a rational linear functional entry by entry takes any real
combination of rational matrices back to their original space. -/
private theorem descend {V : Submodule ℚ (Array I ℚ)} {X : Array I ℝ} (h : X ∈ extend V) :
    ∀ φ : ℝ →ₗ[ℚ] ℚ, (Matrix.of fun i j => φ (X i j)) ∈ V := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, rfl⟩ := hx
    intro φ
    have e : (Matrix.of fun i j => φ (Rat.castHom ℝ (Y.val i j))) = φ 1 • Y.val := by
      apply Matrix.ext
      intro i j
      change φ (Rat.castHom ℝ (Y.val i j)) = φ 1 * Y.val i j
      simpa only [mul_one, one_mul, mul_comm] using over_rat φ (Y.val i j) 1
    change (Matrix.of fun i j => φ (Rat.castHom ℝ (Y.val i j))) ∈ V
    rw [e]
    exact V.smul_mem _ Y.property
  | zero =>
    intro φ
    simp only [Matrix.zero_apply, map_zero]
    exact V.zero_mem
  | add x y _ _ hx hy =>
    intro φ
    convert V.add_mem (hx φ) (hy φ) using 1
    ext i j
    simp
  | smul a x _ hx =>
    intro φ
    exact hx (φ.comp (LinearMap.mul ℚ ℝ a))

private theorem slice_extend_le (V : Submodule ℚ (Array I ℚ)) :
    extend (slice I ℚ ⊓ V) ≤ slice I ℝ ⊓ extend V := by
  apply Submodule.span_le.mpr
  rintro _ ⟨Y, rfl⟩
  refine ⟨?_, Submodule.subset_span ⟨⟨Y.val, Y.property.2⟩, rfl⟩⟩
  obtain ⟨e, r, c⟩ := Y.property.1
  exact ⟨fun i a j k b => congrArg (Rat.castHom ℝ) (e i a j k b),
    fun i a j => by simp [r], fun i j b => by simp [c]⟩

variable [Fintype I]

private theorem extension_lower (V : Submodule ℚ (Array I ℚ)) :
    finrank ℚ V ≤ finrank ℝ (extend V) := by
  let B := finBasis ℚ V
  let Y (n : Fin (finrank ℚ V)) : extend V :=
    ⟨Matrix.of fun i j => Rat.castHom ℝ ((B n).val i j), Submodule.subset_span ⟨B n, rfl⟩⟩
  have independent : LinearIndependent ℝ Y := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha k
    apply (Module.forall_dual_apply_eq_zero_iff ℚ (a k)).mp
    intro φ
    refine Fintype.linearIndependent_iff.mp B.linearIndependent (fun n => φ (a n)) ?_ k
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    have e := congrArg (fun X : extend V => φ (X.val i j)) ha
    simp only [Submodule.coe_sum, Matrix.sum_apply, Submodule.coe_smul_of_tower,
      Matrix.smul_apply, smul_eq_mul, Submodule.coe_zero, Matrix.zero_apply,
      map_sum, map_zero] at e ⊢
    refine Eq.trans ?_ e
    refine Finset.sum_congr rfl fun n _ => ?_
    change φ (a n) * (B n).val i j = φ (a n * Rat.castHom ℝ ((B n).val i j))
    rw [mul_comm (a n), over_rat, mul_comm]
  simpa only [Fintype.card_fin] using independent.fintype_card_le_finrank

/-- Intersecting with the slice and extending scalars commute, with the original
rational dimension on the intersection. -/
theorem slice_extension (V : Submodule ℚ (Array I ℚ)) :
    slice I ℝ ⊓ extend V = extend (slice I ℚ ⊓ V) ∧
    finrank ℝ ↥(slice I ℝ ⊓ extend V) = finrank ℚ ↥(slice I ℚ ⊓ V) := by
  have upper : finrank ℝ ↥(slice I ℝ ⊓ extend V) ≤ finrank ℚ ↥(slice I ℚ ⊓ V) := by
    apply scalar_upper
    intro X φ
    refine ⟨?_, descend X.property.2 φ⟩
    obtain ⟨e, r, c⟩ := X.property.1
    exact ⟨fun i a j k b => congrArg φ (e i a j k b),
      fun i a j => by simp [r], fun i j b => by simp [c]⟩
  have lower := extension_lower (slice I ℚ ⊓ V)
  have le := slice_extend_le V
  exact ⟨(Submodule.eq_of_le_of_finrank_le le (upper.trans lower)).symm,
    le_antisymm upper (lower.trans (Submodule.finrank_mono le))⟩

end BHRowChart
