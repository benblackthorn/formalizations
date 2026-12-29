module

public import RFT31P17Statement
public import RFT31CyclicFourier
public import RFT31EdgeFinite
import RFT31P17Parseval

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre

open BoundaryFibre

variable {ξ ω t : ℂ} {x y : Time → ℂ}

theorem forward_total (hω : IsPrimitiveRoot ω 26) (x : Time → ℂ) :
    (∑ k, read (forward ω) x k) = 26 * x 0 := by
  unfold BoundaryFibre.read
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, forward, P17.time_sum hω]
  simp [ite_mul]

theorem cyclic_dual (hω : IsPrimitiveRoot ω 26) : dual (forward ω) (backward ω) := by
  intro x y
  simp only [product_transform hω]
  rw [forward_total hω]
  simp [corr, ZMod.card]

theorem forward_injective (hω : IsPrimitiveRoot ω 26) :
    Function.Injective (read (forward ω)) := by
  intro x y h
  apply sub_eq_zero.mp
  by_contra hn
  apply dual_ne (cyclic_dual hω) hn
  funext k
  change (∑ i : Time, forward ω k i * (x i - y i)) = 0
  rw [← sub_eq_zero] at h
  simpa only [BoundaryFibre.read, mul_sub, Finset.sum_sub_distrib, Pi.sub_apply,
    Pi.zero_apply] using
    congrFun h k

theorem finite_of_passes {w : Time → ℂ} (hω : IsPrimitiveRoot ω 26)
    (hw : P17.passes w) : full ω w := by
  apply finite_fibre (cyclic_dual hω)
  intro S hS hp r _ _ he
  have hu := hw S (r : ℤ) (by simpa [ZMod.card] using he)
  exact hu.elim (Finset.ne_empty_iff_nonempty.mpr hS) hp

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre
