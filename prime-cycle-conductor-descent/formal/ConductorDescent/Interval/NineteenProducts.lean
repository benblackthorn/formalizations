module

public import ConductorDescent.Interval.NineteenRadial

/-!
# Squaring a row supported on two inverse pairs

Products within one side give four contributions at the
identity and the four doubled shifts. Products from opposite
sides occur twice and have negative sign.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [CommGroup G] {Y : G → ℤ} {a b c s t : G}

/-- The shifts obtained by doubling the four supporting shifts. -/
@[expose]
noncomputable def doubled (a b t : G) : ℤ := both (a^2) t + both (b^2) t

/-- The four products involving opposite signs. -/
@[expose]
noncomputable def crossed (a b t : G) : ℤ := both (a*b) t + both (a*b⁻¹) t

omit [Fintype G] in
theorem crossed_flip (a b t : G) : crossed a b t⁻¹ = crossed a b t := by
  rw [crossed,crossed,both_inverse,both_inverse]

omit [Fintype G] in
theorem crossed_comm (a b t : G) : crossed a b t = crossed b a t := by
  rw [crossed,crossed,mul_comm a b,← both_flip (a*b⁻¹),mul_inv_rev,inv_inv]

omit [Fintype G] in
private theorem pulse_at (a b t : G) : pulse b (t⁻¹*a) = pulse (a*b⁻¹) t := by
  have eq : t⁻¹*a = b ↔ t = a*b⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul,eq_mul_inv_iff_mul_eq,eq_comm]
  simp only [pulse,eq]

omit [Fintype G] in
private theorem two_at (a b t : G) :
    both b (t⁻¹*a) + both b (t⁻¹*a⁻¹) = crossed a b t := by
  simp only [crossed,both,pulse_at,inv_inv,mul_inv_rev,mul_comm b a⁻¹,mul_comm b⁻¹ a⁻¹]
  omega

omit [Fintype G] in
private theorem side_at (a t : G) :
    both a (t⁻¹*a) + both a (t⁻¹*a⁻¹) = both (a^2) t + 2 * pulse 1 t := by
  rw [two_at,crossed,sq,mul_inv_cancel,two_mul]
  simp only [both,inv_one]

theorem Four.square (P : Four Y a b) (t : G) :
    action Y Y t = 4 * pulse 1 t + doubled a b t - 2 * crossed a b t := by
  have at_row : action Y Y t = Y (t⁻¹*a) + Y (t⁻¹*a⁻¹) - (Y (t⁻¹*b) + Y (t⁻¹*b⁻¹)) := by
    rw [action, ← sample_both a (fun s => Y (t⁻¹*s)), ← sample_both b (fun s => Y (t⁻¹*s)),
      ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by rw [P.value x,sub_mul]
  simp only [P.value,at_row,doubled]
  have := side_at a t
  have := side_at b t
  have := two_at a b t
  have := two_at b a t
  have := crossed_comm a b t
  omega

end ConductorDescent.Interval.Nineteen
