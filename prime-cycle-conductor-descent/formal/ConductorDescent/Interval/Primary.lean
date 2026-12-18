module

public import ConductorDescent.Statements.Primary
public import ConductorDescent.Statements.CycleTerms
import ConductorDescent.Boundary.Roots
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Primary projection

The exponent is zero modulo the complementary part and one modulo the primary
part. Keeping the same occurrence bijection then transports a cycle partition.
Five fifth roots illustrate why a vanishing sum alone does not suffice.
-/

public section

namespace ConductorDescent

open Boundary

universe u

private theorem projection_fixes {k r : ℕ} (hk : k ≠ 0) (hr : r.Prime)
    {z : ℂ} (hz : z ∈ roots (r ^ k.factorization r)) :
    primaryProjection k r z = z := by
  let d := r ^ k.factorization r
  let b := k / d
  have hc : b.Coprime d := (Nat.coprime_ordCompl hr hk).symm.pow_right _
  let : NeZero d := ⟨pow_ne_zero _ hr.ne_zero⟩
  have hm : b * ((b : ZMod d)⁻¹).val ≡ 1 [MOD d] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
    exact ZMod.coe_mul_inv_eq_one b hc
  exact (pow_eq_pow_of_modEq hm hz).trans (pow_one z)

private theorem projection_image {k r : ℕ} {z : ℂ} (hz : z ∈ roots k) :
    primaryProjection k r z ∈ roots (r ^ k.factorization r) := by
  let d := r ^ k.factorization r
  let b := k / d
  change (z ^ (b * ((b : ZMod d)⁻¹).val)) ^ d = 1
  rw [pow_mul, pow_right_comm, ← pow_mul z b d, mul_comm b d, Nat.ordProj_mul_ordCompl_eq_self,
    hz, one_pow]

/-- The primary projection fixes the primary roots and kills the complementary
roots. It maps each rotated `r`-cycle bijectively onto a cycle, preserving partitions. -/
theorem projection_preserves_cycles :
  ∀ k r : ℕ, 0 < k → r.Prime → r ∣ k →
    let a := k.factorization r
    let b := k / r ^ a
    let π := primaryProjection k r
    1 ≤ a ∧ 0 < b ∧ k = r ^ a * b ∧ ¬ (r ∣ b) ∧
    (∀ z ∈ roots k, π z ∈ roots (r ^ a)) ∧
    (∀ z ∈ roots k, ∀ w ∈ roots k, π (z * w) = π z * π w) ∧
    (∀ z ∈ roots (r ^ a), π z = z) ∧ (∀ z ∈ roots b, π z = 1) ∧
    (∀ z ∈ roots r, π z = z) ∧
    (∀ c ∈ roots k, Set.BijOn π ((fun z => c * z) '' roots r)
      ((fun z => π c * z) '' roots r)) ∧
    ∀ (ι : Type u) (h : ℕ) (W : ι → ℂ), IsRow k W → SplitsIntoCycles h r W →
      SplitsIntoCycles h r (π ∘ W) := by
  intro k r hk hr hd a b π
  have ha : 0 < a := hr.factorization_pos_of_dvd hk.ne' hd
  have mul (z w : ℂ) : π (z * w) = π z * π w := mul_pow _ _ _
  have fixed (z : ℂ) (hz : z ∈ roots r) : π z = z :=
    projection_fixes hk.ne' hr (letter_of_dvd (dvd_pow_self r ha.ne') hz)
  have rotate (c z : ℂ) (hz : z ∈ roots r) : π (c * z) = π c * z := by
    rw [mul, fixed z hz]
  refine ⟨ha, Nat.ordCompl_pos r hk.ne', (Nat.ordProj_mul_ordCompl_eq_self k r).symm,
    Nat.not_dvd_ordCompl hr hk.ne', fun _ hz => projection_image hz, fun z _ w _ => mul z w,
    fun _ => projection_fixes hk.ne' hr, ?_, fixed, ?_, ?_⟩
  · intro z hz
    change z ^ (b * _) = 1
    rw [pow_mul, hz, one_pow]
  · intro c hc
    have hn : π c ≠ 0 := letter_ne_zero (pow_ne_zero a hr.ne_zero) (projection_image hc)
    refine Set.BijOn.mk ?_ ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hz, (rotate c z hz).symm⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
      rw [rotate c z hz, rotate c w hw] at he
      exact congrArg (c * ·) (mul_left_cancel₀ hn he)
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨c * z, ⟨z, hz, rfl⟩, rotate c z hz⟩
  · rintro ι h W _ ⟨c, hc, e, he⟩
    refine ⟨π ∘ c, ?_, e, ?_⟩
    · intro i
      simp only [Function.comp_apply, π, primaryProjection, norm_pow, hc, one_pow]
    · intro i z
      rw [Function.comp_apply, he, rotate _ _ z.2]
      rfl

/-- Projecting the five fifth roots inside the fifteenth roots changes their sum from 0 to 5. -/
theorem projection_of_fifths :
    let W : Fin 5 → ℂ := fun i => root 5 ^ i.val
    IsRow 15 W ∧ rowSum W = 0 ∧ rowSum (primaryProjection 15 3 ∘ W) = 5 := by
  let W : Fin 5 → ℂ := fun i => root 5 ^ i.val
  change IsRow 15 W ∧ rowSum W = 0 ∧ rowSum (primaryProjection 15 3 ∘ W) = 5
  have hζ := root_primitive 5 (by decide)
  have hw : IsRow 5 W := fun _ => letter_pow hζ.pow_eq_one
  have hp := projection_preserves_cycles.{0} 15 3 (by decide) (by decide) (by decide)
  have kill : ∀ z ∈ roots 5, primaryProjection 15 3 z = 1 := by
    have hb : 15 / 3 ^ Nat.factorization 15 3 = 5 := by
      rw [show 15 = 3 * 5 from rfl, Nat.factorization_mul (by decide) (by decide),
        add_apply, Nat.Prime.factorization_self (by decide : Nat.Prime 3),
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 5)]
      decide
    rw [← hb]
    exact hp.2.2.2.2.2.2.2.1
  refine ⟨fun i => letter_of_dvd (by decide : 5 ∣ 15) (hw i), ?_, ?_⟩
  · exact (Fin.sum_univ_eq_sum_range (fun j => root 5 ^ j) 5).trans
      (hζ.geom_sum_eq_zero (by decide))
  · have eq : primaryProjection 15 3 ∘ W = fun _ => 1 := funext fun i => kill _ (hw i)
    rw [eq]
    simp [rowSum]

end ConductorDescent
