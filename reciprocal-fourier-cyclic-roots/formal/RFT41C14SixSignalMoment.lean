module

public import RFT41C14SixSignal

public section

/- Signed integer coefficients first, cubic moment second. No place above two, root evaluation
or jet truncation. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton

/-- Signed multiplicities of the frequencies in the odd-wave expression. -/
def charge (r z t : I) : ℤ :=
  (keyPrice (2*z) t - keyPrice (-(2*z)) t) -
   ((keyPrice (z+r) t - keyPrice (-(z+r)) t) +
    (keyPrice (z-r) t - keyPrice (-(z-r)) t))

theorem charge_total (r z : I) : (∑ t, charge r z t) = 0 := by
  simp [charge,keyPrice,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem charge_wave (ψ : ℂ) (r z : I) :
    spec ψ (charge r z) 1 = signal ψ r z := by
  have eq : spec ψ (charge r z) 1 =
      (spec ψ (keyPrice (2*z)) 1 - spec ψ (keyPrice (-(2*z))) 1) -
      ((spec ψ (keyPrice (z+r)) 1 - spec ψ (keyPrice (-(z+r))) 1) +
       (spec ψ (keyPrice (z-r)) 1 - spec ψ (keyPrice (-(z-r))) 1)) := by
    simp only [spec,charge,Int.cast_sub,Int.cast_add,sub_mul,add_mul,
      Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [eq]
  simp only [price_wave,signal,oddWave]

/-- Third moment of the integral coefficient list modulo seven. -/
def cubicPrice (c : I → ℤ) : I := ∑ t : I, (c t : I)*t^3

theorem cubic_key (a : I) : cubicPrice (keyPrice a) = a^3 := by
  unfold cubicPrice
  rw [Finset.sum_eq_single a]
  · simp [keyPrice]
  · intro t _ ne
    simp [keyPrice,ne]
  · simp

theorem cubic_charge (r z : I) : cubicPrice (charge r z) =
    12 * z * (z^2-r^2) := by
  have eq : cubicPrice (charge r z) =
      (cubicPrice (keyPrice (2*z)) - cubicPrice (keyPrice (-(2*z)))) -
      ((cubicPrice (keyPrice (z+r)) - cubicPrice (keyPrice (-(z+r)))) +
       (cubicPrice (keyPrice (z-r)) - cubicPrice (keyPrice (-(z-r))))) := by
    simp only [cubicPrice,charge,Int.cast_sub,Int.cast_add,sub_mul,add_mul,
      Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [eq]
  simp only [cubic_key]
  ring

theorem signal_moment {ψ : ℂ} (hp : IsPrimitiveRoot ψ 7) {r z w : I}
    (zero : signal ψ r z + signal ψ r w = 0) :
    (z+w)*(z^2+w^2-z*w-r^2)=0 := by
  let c := fun t => charge r z t + charge r w t
  have ev : spec ψ c 1 = 0 := by
    have e : spec ψ c 1 = spec ψ (charge r z) 1 + spec ψ (charge r w) 1 := by
      simp only [spec,c,Int.cast_add,add_mul,Finset.sum_add_distrib]
    rw [e,charge_wave,charge_wave,zero]
  have aug : (∑ t, c t) = 0 := by
    simp only [c,Finset.sum_add_distrib,charge_total,add_zero]
  have all := spec_one_aug_zero ψ hp c ev aug
  have mom : cubicPrice c = 0 := by
    unfold cubicPrice
    apply Finset.sum_eq_zero
    intro t _
    rw [all t,Int.cast_zero,zero_mul]
  have add : cubicPrice c = cubicPrice (charge r z) + cubicPrice (charge r w) := by
    simp only [cubicPrice,c,Int.cast_add,add_mul,Finset.sum_add_distrib]
  rw [add,cubic_charge,cubic_charge] at mom
  apply mul_left_cancel₀ (show (12:I) ≠ 0 by decide)
  rw [mul_zero]
  linear_combination mom

end RF.T41.Fourteen.Rows.Six
