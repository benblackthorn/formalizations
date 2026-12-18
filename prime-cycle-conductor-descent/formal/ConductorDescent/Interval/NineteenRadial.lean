module

public import ConductorDescent.Interval.NineteenFour

/-!
# Indicators of opposite shifts

Use the two translates of a point indicator to keep each
inverse pair together when multiplying the signed row.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {Y : G → ℤ} {a b c s t : G}

/-- One contribution from each orientation of the indicated shift. -/
@[expose]
noncomputable def both (a t : G) : ℤ := pulse a t + pulse a⁻¹ t

omit [Fintype G] in
theorem both_at (ne : a ≠ a⁻¹) (t : G) :
    both a t = if t = a ∨ t = a⁻¹ then 1 else 0 := by
  by_cases left : t = a
  · simp [both,pulse,left,ne]
  simp [both,pulse,left]

omit [Fintype G] in
theorem both_inverse (a t : G) : both a t⁻¹ = both a t := by
  simp only [both,pulse,inv_eq_iff_eq_inv,inv_inv]
  exact add_comm _ _

omit [Fintype G] in
theorem both_flip (a t : G) : both a⁻¹ t = both a t := by
  rw [both,both,inv_inv,add_comm]

theorem both_sum (a : G) : ∑ t, both a t = 2 := by
  simp only [both,sum_add_distrib,pulse_sum]
  rfl

theorem sample_both (a : G) (v : G → ℤ) :
    ∑ t, both a t * v t = v a + v a⁻¹ := by
  simp only [both,add_mul,sum_add_distrib,sample]

namespace Four

variable (P : Four Y a b)
include P

theorem different : a ≠ b := by
  intro eq
  have := P.pos
  rw [eq,P.neg] at this
  omega

theorem opposite : a ≠ b⁻¹ := by
  intro eq
  have := P.pos
  rw [eq,P.signed.symmetric,P.neg] at this
  omega

theorem value (t : G) : Y t = both a t - both b t := by
  have left : Y t = 1 ↔ t = a ∨ t = a⁻¹ := by
    rw [← on_side,P.plus,mem_insert,mem_singleton]
  have right : Y t = -1 ↔ t = b ∨ t = b⁻¹ := by
    rw [← on_side,P.minus,mem_insert,mem_singleton]
  simp only [both_at (P.signed.distinct P.left),both_at (P.signed.distinct P.right),
    ← left,← right]
  rcases P.signed.values t with h | h | h <;> norm_num [h]

end Four

end ConductorDescent.Interval.Nineteen
