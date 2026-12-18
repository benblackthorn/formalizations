module

public import ConductorDescent.Interval.NineteenSigns

/-!
# Balancing the two signs

A single row contributes seventy-two differences equal to one
across all shifts. The two exceptional profiles must therefore
occur equally often.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {e f : G → Fin 5} {t s : G} {i j d : Fin 5}

private theorem by_site (e : G → Fin 5) (d : Fin 5) :
    ∑ t, digitCount (differenceWord e t) d = ∑ x, digitCount e (e x - d) := by
  simp only [value_count,differenceWord]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have eq (z : Fin 5) : e x - z = d ↔ z = e x - d := by
    rw [sub_eq_iff_eq_add,eq_sub_iff_add_eq,add_comm,eq_comm]
  simp only [eq]
  exact Equiv.sum_comp (Equiv.mulLeft x) (fun y => if e y = e x - d then 1 else 0)

theorem Content.ones (h : Content e) (size : Fintype.card G = 19) :
    ∑ t, digitCount (differenceWord e t) 1 = 72 := by
  rw [by_site]
  have all := sum_congr (s₁ := univ) rfl (fun x _ => h (e x - 1))
  simp only [sum_add_distrib,sub_eq_zero,← value_count,sum_const,card_univ,size,smul_eq_mul] at all
  have four : digitCount e 1 = 4 := by simpa using h 1
  omega

theorem Histograms.signed (h : Histograms e f) : Signed (sign e f) := by
  refine ⟨h.size,sign_zero _ _,sign_values _ _,h.symmetric,?_⟩
  have count : ∑ t, tally e f t 1 = 144 := by
    unfold tally
    rw [sum_add_distrib,h.left.ones h.size,h.right.ones h.size]
  have point (t : G) :
      (tally e f t 1 : ℤ) + (if t = 1 then 8 else 0) = 8 + 7 * sign e f t := by
    by_cases eq : t = 1
    · simp [eq,at_zero,sign_zero]
    rw [ite_eq_right eq,add_zero]
    exact (h.recorded eq).1
  have sum := sum_congr (s₁ := univ) rfl (fun t _ => point t)
  rw [sum_add_distrib,sum_add_distrib,← Nat.cast_sum,count,← mul_sum,sum_const,
    card_univ,h.size,sum_ite_eq',ite_eq_left (mem_univ _)] at sum
  norm_num at sum
  omega

end ConductorDescent.Interval.Nineteen
