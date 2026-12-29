module

public import RFT31CyclicDual
import RFT31P17Parseval
import RFT31RigidFourier

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre

open BoundaryFibre

variable {ξ ω t : ℂ} {x y : Time → ℂ}

theorem zero_period (hx : unitRow x) : period x 0 = 26 := by
  simp [period, div_self, unit_ne hx, ZMod.card]

theorem pooled_period (h : isPair x y) (j : Time) :
    period x j + period y j = (if j = 0 then 54 else 0) - 2 := by
  by_cases hj : j = 0
  · subst j
    rw [zero_period h.1, zero_period h.2.1]
    norm_num
  · rw [ite_eq_right hj, zero_sub]
    exact h.2.2 j hj

theorem forward_const (hω : IsPrimitiveRoot ω 26) (k : Time) :
    (∑ j : Time, forward ω k j) = if k = 0 then 26 else 0 := by
  calc
    _ = ∑ j : Time, (ω ^ j.val) ^ k.val :=
      Finset.sum_congr rfl fun _ _ => RigidTrace.exchange _ _ _
    _ = _ := P17.time_sum hω k

/-- The two actual individual profiles add to 2 at zero, 54 elsewhere. -/
theorem pooled_profile (hω : IsPrimitiveRoot ω 26) (h : isPair x y) (k : Time) :
    profile (forward ω) (backward ω) x k + profile (forward ω) (backward ω) y k =
      pooled k := by
  rw [profile_transform hω, profile_transform hω, BoundaryFibre.read, BoundaryFibre.read,
    ← Finset.sum_add_distrib]
  simp only [← mul_add, pooled_period h, mul_sub, Finset.sum_sub_distrib]
  have hz : (∑ j : Time, forward ω k j * (if j = 0 then 54 else 0)) = 54 := by
    simp [mul_ite, forward]
  rw [hz, ← Finset.sum_mul, forward_const hω]
  by_cases hk : k = 0 <;> norm_num [pooled, hk]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre
