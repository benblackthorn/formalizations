/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.LatticePoints

/-!
# D-weak stability in Gram-determinant form

Facts about `WeaklyStableGram D L`: `D > 0`, and every family of `k` vectors of `L` with
positive Gram determinant has Gram determinant at least `D^(2k)`. For `D > 0`,
`L` satisfies the condition at `D` if and only if `D⁻¹L` (`scaleLattice`) satisfies
it at `1`. In that case every nonzero vector of `L` has norm at least `D`.
-/

public section

noncomputable section
open scoped InnerProductSpace

namespace HadamardCount.LatticePoints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem mem_scaleLattice_iff (a : ℝ) (L : Submodule ℤ E) (x : E) :
    x ∈ scaleLattice a L ↔ ∃ y ∈ L, a • y = x := by
  exact Submodule.mem_map

/-- Multiplying each of `k` vectors by `a` multiplies their Gram determinant by
`a^(2k)`. -/
theorem gram_det_smul (a : ℝ) {k : ℕ} (u : Fin k → E) :
    (Matrix.gram ℝ (fun i => a • u i)).det =
      a ^ (2 * k) * (Matrix.gram ℝ u).det := by
  have hGram : Matrix.gram ℝ (fun i => a • u i) = (a * a) • Matrix.gram ℝ u := by
    ext i j
    simp only [Matrix.gram_apply, Matrix.smul_apply, smul_eq_mul, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [hGram, Matrix.det_smul, Fintype.card_fin, mul_pow, two_mul, pow_add]

/-- For `D > 0`, `L` satisfies `WeaklyStableGram` at `D` if and only if `D⁻¹L`
satisfies it at `1`. -/
theorem weaklyStableGram_iff_scale_inv {D : ℝ} (hD : 0 < D) (L : Submodule ℤ E) :
    WeaklyStableGram D L ↔ WeaklyStableGram 1 (scaleLattice D⁻¹ L) := by
  constructor
  · rintro ⟨_, h⟩
    refine ⟨zero_lt_one, fun k u hu hd => ?_⟩
    rw [one_pow]
    choose v hv heq using fun i => (mem_scaleLattice_iff _ _ _).mp (hu i)
    have huv : u = fun i => D⁻¹ • v i := funext fun i => (heq i).symm
    rw [huv, gram_det_smul, inv_pow] at hd ⊢
    have hpow : 0 < D ^ (2 * k) := pow_pos hD _
    have hd' : 0 < (Matrix.gram ℝ v).det :=
      pos_of_mul_pos_right hd (inv_nonneg.mpr hpow.le)
    simpa only [← div_eq_inv_mul, le_div_iff₀ hpow, one_mul] using h k v hv hd'
  · rintro ⟨_, h⟩
    refine ⟨hD, fun k u hu hd => ?_⟩
    have hpow : 0 < D ^ (2 * k) := pow_pos hD _
    have hsu (i : Fin k) : D⁻¹ • u i ∈ scaleLattice D⁻¹ L :=
      (mem_scaleLattice_iff _ _ _).mpr ⟨u i, hu i, rfl⟩
    have hsd : 0 < (Matrix.gram ℝ (fun i => D⁻¹ • u i)).det := by
      rw [gram_det_smul, inv_pow]
      exact mul_pos (inv_pos.mpr hpow) hd
    have H := h k (fun i => D⁻¹ • u i) hsu hsd
    rw [one_pow, gram_det_smul, inv_pow] at H
    simpa only [← div_eq_inv_mul, le_div_iff₀ hpow, one_mul] using H

/-- Every nonzero vector of a lattice that satisfies `WeaklyStableGram D` has norm at
least `D`: apply the condition to the family of that one vector. -/
theorem WeaklyStableGram.norm_ge_of_mem {D : ℝ} {L : Submodule ℤ E}
    (h : WeaklyStableGram D L) {x : E} (hx : x ∈ L) (hx0 : x ≠ 0) :
    D ≤ ‖x‖ := by
  let u : Fin 1 → E := fun _ => x
  have hf : (Matrix.gram ℝ u).det = ‖x‖ ^ 2 := by
    rw [Matrix.det_fin_one]
    exact real_inner_self_eq_norm_sq x
  have hd : 0 < (Matrix.gram ℝ u).det := by
    rw [hf]
    exact pow_pos (norm_pos_iff.mpr hx0) _
  have hs := h.2 1 u (fun _ => hx) hd
  rw [hf] at hs
  exact (sq_le_sq₀ h.1.le (norm_nonneg x)).mp hs

end HadamardCount.LatticePoints
