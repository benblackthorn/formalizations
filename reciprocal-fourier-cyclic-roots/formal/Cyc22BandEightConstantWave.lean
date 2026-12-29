module

public import Cyc22BandEightConstantBits

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight
namespace ConstantFourier

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
  (phase phase_add phase_ne sign up)

/-- Two point masses of weights one and a free scalar. -/
@[expose] def dipole (a b : K) (e : ℂ) (x : K) : ℂ :=
  (if x = a then 1 else 0) + e * (if x = b then 1 else 0)

/-- Rescaling and phase shift of the signal by a chosen origin. -/
@[expose] def gauge (q : C22ProjectiveRoot) (o : K) (d : ℂ)
    (W : K → ℂ) (x : K) : ℂ := d * W x * phase q (-(x*o))

theorem dipole_wave (q : C22ProjectiveRoot) (a b : K) (e : ℂ) (t : K) :
    (∑ x : K, dipole a b e x * phase q (x*t)) =
      phase q (a*t) + e * phase q (b*t) := by
  simp [dipole,add_mul,mul_ite,ite_mul,Finset.sum_add_distrib]

theorem spike {a b s : K} (n : a ≠ b) (hs : s = 1 ∨ s = -1)
    (q : C22ProjectiveRoot) (o : K) (e : ℂ) :
    gauge q o (11 * up s) (dipole a b e) a ≠ 0 := by
  have ha : dipole a b e a = 1 := by simp [dipole,n]
  rw [gauge,ha,mul_one]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (nonzero_mark hs)) (phase_ne q _)

theorem off_pair {a b x : K} (hx : x ∉ ({a,b} : Finset K))
    (q : C22ProjectiveRoot) (o : K) (e d : ℂ) :
    gauge q o d (dipole a b e) x = 0 := by
  rw [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
  simp [gauge,dipole,hx.1,hx.2]

theorem move_origin (q : C22ProjectiveRoot) (o v : K) (d : ℂ)
    (W : K → ℂ) (α j : Fin 2) :
    (∑ x : K, gauge q o d W x * (sign α j * phase q (x*v))) =
    sign α j * (d * (∑ x : K, W x * phase q (x*(v-o)))) := by
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [gauge,show x*(v-o) = -(x*o)+x*v by ring,phase_add]
  ring

theorem balance {A X B S : ℂ} (h : A * X = B * S) (D w : ℂ) :
    D * (A * (11 * -(X*w))) + D*B * (11*S*w) = 0 := by
  calc
    _ = 11 * D * w * (B * S - A * X) := by ring
    _ = 0 := by rw [h,sub_self,mul_zero]

end ConstantFourier
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight

end
