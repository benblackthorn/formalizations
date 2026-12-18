module

public import ConductorDescent.Interval.Peak.TwoLags

/-!
# First and second moments of intersections with translates
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Exit

/-- The size of $xH ∩ A$. -/
@[expose] noncomputable def visits (A H : Finset G) (x : G) : ℕ :=
  (H.filter fun u => x*u ∈ A).card

theorem first (A H : Finset G) : (∑ x, visits A H x) = H.card * A.card := by
  simp only [visits,card_filter]
  rw [sum_comm]
  have one (u : G) : (∑ x, if x*u ∈ A then 1 else 0 : ℕ) = A.card := by
    refine (Equiv.sum_comp (Equiv.mulRight u) (fun z => if z ∈ A then 1 else 0)).trans ?_
    simp
  simp only [one,sum_const,smul_eq_mul]

private theorem joint (A : Finset G) (u v : G) :
    (∑ x, (if x*u ∈ A then 1 else 0 : ℕ) * (if x*v ∈ A then 1 else 0)) =
      cuts A A (u⁻¹*v) := by
  let f := fun z => if z ∈ A then (if z*(u⁻¹*v) ∈ A then 1 else 0 : ℕ) else 0
  have e := Equiv.sum_comp (Equiv.mulRight u) f
  simp only [Equiv.coe_mulRight,f,← mul_assoc,mul_inv_cancel_right] at e
  conv_rhs at e => rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp only [mul_assoc] at e
  rw [cuts,card_filter,← e]
  refine sum_congr rfl ?_
  intro x _
  split <;> simp

theorem second (A H : Finset G) :
    (∑ x, visits A H x ^ 2) = ∑ u ∈ H, ∑ v ∈ H, cuts A A (u⁻¹*v) := by
  simp only [visits,card_filter,sq,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro u _
  rw [sum_comm]
  refine sum_congr rfl (fun v _ => ?_)
  rw [← joint]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

end Exit

end ConductorDescent.Interval.Peak
