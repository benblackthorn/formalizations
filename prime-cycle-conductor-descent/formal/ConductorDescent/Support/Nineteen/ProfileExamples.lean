module

public import ConductorDescent.Statements.NineteenCirculants
import ConductorDescent.Support.Nineteen.ProfileIdentities
import ConductorDescent.Support.Nineteen.Tripling
import ConductorDescent.Support.Nineteen.DistanceBounds
import ConductorDescent.Support.Nineteen.PositiveForms
import ConductorDescent.Support.Nineteen.FourthMoment
import ConductorDescent.Support.Nineteen.UniformDigits

/-!
# Examples for the profile and moment bounds
-/

public section

namespace ConductorDescent.Examples.AtNineteen

open Statements Statements.Order19 Boundary Finset
open scoped Classical

local notation "a₀" => (Multiplicative.ofAdd (1 : ZMod 19))
local notation "b₀" => (a₀ ^ 3)

/-- The zero circulant satisfies both hypotheses. On the constant column of
ones the right hand side of the square bound is strictly positive. -/
theorem zero_circulant :
    ∃ Y, SignedCirculant Y ∧ SquareBound Y ∧
      ∃ v : Time → ℝ, v 1 = 1 ∧
        49 * ∑ t, (applyReal Y v t) ^ 2 < 320 * ∑ t, (v t) ^ 2 := by
  refine ⟨fun _ => 0, ?_, ?_, fun _ => 1, rfl, ?_⟩
  · simp [SignedCirculant]
  · intro v
    simp only [applyReal, Int.cast_zero, mul_zero, sum_const_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have size : Fintype.card Time = 19 := by decide
    simp [applyReal, size]

/-- At b = 3a a doubled and a crossed entry meet. -/
theorem collision_row :
    ∃ Y, FourEntries Y a₀ b₀ ∧ squareRow Y 1 = 4 ∧
      (∑ t, (squareRow Y t) ^ 2) = 28 ∧ ¬ SquareBound Y := by
  let Y := fun t => inverseSites a₀ t - inverseSites b₀ t
  have signs : SignedCirculant Y := by
    refine ⟨by decide +kernel,?_,by decide +kernel⟩
    simp [Y,inverseSites,sum_sub_distrib,sum_add_distrib]
  have four : FourEntries Y a₀ b₀ := by
    refine ⟨signs,Set.ext fun x => ?_,Set.ext fun x => ?_⟩
    · change Y x = 1 ↔ x = a₀ ∨ x = a₀⁻¹
      revert x
      decide +kernel
    change Y x = -1 ↔ x = b₀ ∨ x = b₀⁻¹
    revert x
    decide +kernel
  have bound := circulant_bounds_at_nineteen Y signs
  have moment := fourth_moment_at_nineteen Y _ _ four
  refine ⟨Y,four,?_,?_,fun h => ?_⟩
  · rw [bound.2.1]
    decide +kernel
  · simp_rw [moment.1]
    decide +kernel
  have ne : Y a₀ ≠ 0 := by decide +kernel
  exact ne (uniform_profiles_at_nineteen.1 Y signs h a₀)

/-- Both profile classes have members. The exceptional triple incurs charge
at the first adjacent pair. -/
theorem profile_inputs :
    (∃ U : Multiset Digit, U.card = 4 ∧ 0 ∉ U ∧ U.sum = 0 ∧ Symmetric U) ∧
    (∃ U : Multiset Digit, U.card = 4 ∧ 0 ∉ U ∧ U.sum = 0 ∧ Asymmetric U) ∧
    (∃ x y z : Digit, x + y + z = 2 ∧ x + y = 1 ∧
      distance (x - 1) + distance (y - 1) + distance (z - 1) < 3) := by
  refine ⟨⟨{1,4,2,3},by decide,by decide,by decide,1,2,by decide,by decide,?_⟩,
    ⟨{1,1,1,2},by decide,by decide,by decide,1,by decide,?_⟩,⟨1,0,1,by decide⟩⟩ <;> rfl

/-- The symmetric shape cannot account for three copies of one. -/
theorem triple_one : Asymmetric ({1, 1, 1, 2} : Multiset Digit) := by
  have h := profile_shapes_at_nineteen.1 {1, 1, 1, 2} (by decide) (by decide) (by decide)
  apply h.resolve_left
  unfold Order19.Symmetric
  decide +kernel

/-- The low-cost triple (1,0,1) incurs the adjacent charge. -/
theorem cheap_steps :
    ∃ x y z : Digit, x + y + z = 2 ∧
      distance (x - 1) + distance (y - 1) + distance (z - 1) < 3 ∧
      ({x, y, z} : Multiset Digit) = {1, 1, 0} ∧ (x + y = 1 ∨ y + z = 1) := by
  obtain ⟨x, y, z, s, _, small⟩ := profile_inputs.2.2
  exact ⟨x, y, z, s, small, (three_step_inequalities_at_nineteen.1 x y z).2.1 s small⟩

/-- Doubling can be reached by tripling. Its ninth iterate acts with
different multipliers on lags and fifth-root exponents. -/
theorem double_lag :
    ∃ j : Fin 18, (2 : ZMod 19) = 3 ^ j.val ∧
      (2 : ZMod 19) ^ 9 = -1 ∧ (2 : Digit) ^ 9 = 2 := by
  obtain ⟨all, time, digit, _⟩ := tripling_at_nineteen
  obtain ⟨j, eq⟩ := all 2 (by decide)
  exact ⟨j, eq, time, digit⟩
end ConductorDescent.Examples.AtNineteen
