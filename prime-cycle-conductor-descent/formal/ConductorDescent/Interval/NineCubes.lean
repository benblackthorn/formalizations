module

public import ConductorDescent.Interval.NineTotals

/-!
# Lags of order three

The two nonidentity lags of a subgroup of order three
have equal overlaps by inversion. Their value follows
from the subgroup total.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Finset
open scoped Classical

variable {H : Type v} [Group H] [Fintype H] {f g : H → ℕ}

theorem dot_inv (f : H → ℕ) (t : H) : dot f t⁻¹ = dot f t := by
  unfold dot
  conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight t)]
  simp only [Equiv.coe_mulRight,mul_inv_cancel_right]
  exact sum_congr rfl fun _ _ => Nat.mul_comm _ _

theorem Totals.zero (s : Totals f g) : dot f 1 + dot g 1 = 56 := by
  simpa using s.2 {1} (by simp) (by simp)

theorem Totals.cube (s : Totals f g) {t : H} (ne : t ≠ 1) (cubed : t^3 = 1) :
    dot f t + dot g t = 42 := by
  have step : t^2 = t⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact cubed)
  have diff : t ≠ t⁻¹ := by
    intro eq
    apply ne
    have h : t^2 = 1 := (sq t).trans ((congrArg (t*·) eq).trans (mul_inv_cancel t))
    exact eq.trans (step.symm.trans h)
  let U : Finset H := {1,t,t⁻¹}
  have closed : ∀ x ∈ U, x^2 ∈ U := by
    intro x hx
    simp only [U,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [U,inv_pow,step]
  have sum := s.2 U (by simp [U]) closed
  have h : 1 ≠ t⁻¹ := (inv_ne_one.mpr ne).symm
  simp only [U,sum_insert,mem_insert,mem_singleton,ne.symm,h,diff,not_false_eq_true,
    or_self,sum_singleton,card_insert_of_notMem,card_singleton,dot_inv,s.zero] at sum
  omega

theorem ninth (n : Fintype.card H = 9) (t : H) : t^9 = 1 := by rw [← n]; exact pow_card_eq_one

private theorem exact_order (n : Fintype.card H = 9) {t : H} (ne : t^3 ≠ 1) :
    orderOf t = 9 := by
  have d : orderOf t ∣ Fintype.card H := orderOf_dvd_card
  rw [n] at d
  have m : ¬ orderOf t ∣ 3 := fun q => ne (orderOf_dvd_iff_pow_eq_one.mp q)
  have lower : orderOf t ≤ 9 := Nat.le_of_dvd (by decide) d
  exact (by decide : ∀ i : Fin 10, i.val ∣ 9 → ¬i.val ∣ 3 → i.val = 9)
    ⟨orderOf t,Nat.lt_succ_of_le lower⟩ d m

theorem cycle (n : Fintype.card H = 9) {t : H} (ne : t^3 ≠ 1) (f : H → ℕ) :
    (∑ y, f y) = ∑ i : Fin 9, f (t^i.val) := by
  let P := fun i : Fin 9 => t^i.val
  have h : Function.Bijective P := by
    refine (Fintype.bijective_iff_injective_and_card P).mpr
      ⟨fun i j e => Fin.ext ?_,by rw [n,Fintype.card_fin]⟩
    have ord := exact_order n ne
    exact pow_injOn_Iio_orderOf (show i.val < orderOf t by omega)
      (show j.val < orderOf t by omega) e
  exact (Equiv.sum_comp (Equiv.ofBijective P h) f).symm

end ConductorDescent.Interval.Nine
