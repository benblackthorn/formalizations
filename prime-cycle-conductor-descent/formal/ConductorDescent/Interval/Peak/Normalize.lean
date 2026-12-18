module

public import ConductorDescent.Interval.Peak.Orbit
import Mathlib.Tactic.Linarith

/-!
# A unit eigenvector whose square has zero block sums
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Full

open Matrix
open scoped ComplexOrder

namespace Setup

variable {k : Bool → Bool → G → ℝ}

theorem unit_vector (h : Setup k) (lo : 43 ≤ Fintype.card G) (odd : Odd (Fintype.card G)) :
    ∃ (r : ℝ) (w : Vec G), 0 < r ∧ 4*(Fintype.card G:ℝ)^2 ≤ 6*(Fintype.card G:ℝ)*r ∧
      (∑ i, ‖w i‖ ^ 2 = 1) ∧ block k *ᵥ w = r • w ∧ ∀ i, ∑ g, w (i,g)^2 = 0 := by
  obtain ⟨r,v,nz,ev,b⟩ := h.large
  have lb : 43 ≤ (Fintype.card G:ℝ) := by exact_mod_cast lo
  have gt : 2 < r := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 6*(Fintype.card G:ℝ) by positivity)
    nlinarith
  obtain ⟨u,nu,eu,zu⟩ := h.isotropic odd gt nz ev
  have pos : 0 < ∑ x, ‖u x‖ ^ 2 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp nu
    refine sum_pos' (fun x _ => sq_nonneg _) ⟨j,mem_univ _,?_⟩
    exact pow_pos (norm_pos_iff.mpr hj) _
  let c := (Real.sqrt (∑ x, ‖u x‖ ^ 2))⁻¹
  refine ⟨r,c • u,by linarith,b,?_,?_,?_⟩
  · simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← mul_sum]
    rw [show c^2 = (∑ x, ‖u x‖ ^ 2)⁻¹ from by unfold c; rw [inv_pow,Real.sq_sqrt pos.le]]
    exact inv_mul_cancel₀ pos.ne'
  · rw [mulVec_smul,eu,smul_comm]
  intro i
  simp only [Pi.smul_apply,Complex.real_smul,mul_pow,← mul_sum,zu,mul_zero]

end Setup

end Full

end ConductorDescent.Interval.Peak
