module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import RFT31CyclicStatement
import RFT31RigidFourier

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre

open BoundaryFibre

variable {ξ ω t : ℂ} {x y : Time → ℂ}

theorem unit_ne (hx : unitRow x) (j : Time) : x j ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hx j]; exact one_ne_zero)

/-- Cyclic bilinear correlation with the shift on the first argument. -/
noncomputable abbrev corr (x y : Time → ℂ) (h : Time) :=
  ∑ j : Time, x (j + h) * y j

theorem character_step (hω : IsPrimitiveRoot ω 26) (k j h : Time) :
    forward ω k (j + h) * backward ω k j = forward ω k h := by
  have hk : (ω ^ k.val) ^ 26 = 1 := by
    rw [RigidTrace.exchange, hω.pow_eq_one, one_pow]
  have hi := RigidTrace.unit_conj_power
    (RigidTrace.unit_conj_power (RigidTrace.unit_conj hω (by decide)) k.val) j.val
  unfold backward forward
  rw [RigidTrace.periodic_add hk, mul_comm ((ω ^ k.val) ^ j.val), mul_assoc, hi, mul_one]

theorem product_transform (hω : IsPrimitiveRoot ω 26) (x y : Time → ℂ) (k : Time) :
    read (forward ω) x k * read (backward ω) y k = read (forward ω) (corr x y) k := by
  calc
    _ = ∑ j : Time, ∑ i : Time,
        forward ω k i * x i * (backward ω k j * y j) := by
      rw [BoundaryFibre.read, BoundaryFibre.read, Finset.mul_sum]
      simp only [Finset.sum_mul]
    _ = ∑ j : Time, ∑ h : Time, forward ω k h * (x (j + h) * y j) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      symm
      refine Fintype.sum_equiv (Equiv.addLeft j) _ _ ?_
      intro h
      change _ = forward ω k (j + h) * x (j + h) * (backward ω k j * y j)
      rw [mul_mul_mul_comm (forward ω k (j + h)), character_step hω]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [BoundaryFibre.read, corr, Finset.mul_sum]

theorem profile_transform (hω : IsPrimitiveRoot ω 26) (x : Time → ℂ) (k : Time) :
    profile (forward ω) (backward ω) x k = read (forward ω) (period x) k := by
  have hp : corr x (inverse x) = period x := by
    funext h
    simp only [corr, inverse, period, div_eq_mul_inv]
  rw [profile, product_transform hω, hp]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre
