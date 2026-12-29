module

public import RFT31NinthStatement
public import RFT31CyclicMates
import RFT31RigidFourier

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre

open BoundaryFibre CyclicFibre RigidTrace

variable {ξ ω : ℂ} {x y : Pair}

theorem row_zero (w : Word) (ξ : ℂ) : row w ξ 0 = 1 := by
  rw [row, sub_self, ZMod.val_zero, pow_zero]

theorem row_unit (w : Word) (hξ : IsPrimitiveRoot ξ 9) : unitRow (row w ξ) := by
  intro j
  rw [row, norm_pow, hξ.norm'_eq_one (by decide), one_pow]

theorem row_torsion (w : Word) (hξ : IsPrimitiveRoot ξ 9) (j : Time) :
    IsOfFinOrder (row w ξ j) :=
  (hξ.isOfFinOrder (by decide)).pow

theorem row_period (w : Word) (hξ : IsPrimitiveRoot ξ 9) (h : Time) :
    period (row w ξ) h = autocorrelation w ξ h := by
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [div_eq_iff (unit_ne (row_unit w hξ) j), row, row, ← periodic_add hξ.pow_eq_one]
  rw [sub_add_sub_cancel]

theorem row_profile (w : Word) (hξ : IsPrimitiveRoot ξ 9)
    (hω : IsPrimitiveRoot ω 26) (k : Time) :
    profile (forward ω) (backward ω) (row w ξ) k = energy w ξ ω k := by
  rw [profile_transform hω, fourier w hξ hω]
  refine Finset.sum_congr rfl ?_
  intro h _
  change forward ω k h * period (row w ξ) h = autocorrelation w ξ h * forward ω k h
  rw [row_period w hξ, mul_comm]

theorem original_mate (h : validAtRoots x) (b : Bool) (hξ : IsPrimitiveRoot ξ 9) :
    row (x (!b)) ξ ∈ torsionMates (row (x b) ξ) := by
  refine ⟨⟨row_zero _ _, row_unit _ hξ, row_unit _ hξ, ?_⟩, row_torsion _ hξ⟩
  intro j hj
  rw [row_period _ hξ, row_period _ hξ]
  cases b
  · exact h ξ hξ j hj
  · rw [add_comm]
    exact h ξ hξ j hj

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre
