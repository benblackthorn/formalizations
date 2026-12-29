module

public import Cyc22PlaneGauss
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The full labelled character sum and the positive-frequency shift, both with the same q. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- The affine-plane linear part with all labels kept distinct. -/
@[expose] noncomputable def charge (B : Signal) : Signal :=
  fun x => ∑ y : F, B y * signWave (x - y)

/-- Coefficient scaling; pointwise rather than changing the exponent. -/
@[expose] noncomputable def scale (c : ℂ) (A : Signal) : Signal := fun x => c * A x

theorem charge_read (q : C22ProjectiveRoot) (B : Signal) (t : F) :
    ft q (charge B) t = signWave t * gauss q * ft q B t := by
  rw [ft_wave, ft_wave]
  simp only [charge, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = B y * ∑ x : F, signWave (x - y) * capWave q (t * x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [translate_read]; ring

theorem charge_support {Y : Keys} {B : Signal} (w : Within Y B) (x : F) :
    charge B x = ∑ y ∈ Y, B y * signWave (x - y) := by
  symm
  apply Finset.sum_subset (Finset.subset_univ Y)
  intro y _ hy
  have hz : B y = 0 := by by_contra z; exact hy (w y z)
  rw [hz, zero_mul]

theorem ft_scale (q : C22ProjectiveRoot) (c : ℂ) (A : Signal) (t : F) :
    ft q (scale c A) t = c * ft q A t := by
  simp only [ft_wave, scale, Finset.mul_sum, mul_assoc]

theorem scale_within {A : Signal} {X : Keys} (w : Within X A) (c : ℂ) :
    Within X (scale c A) := by
  intro x hx
  apply w x
  intro e
  exact hx (show c * A x = 0 by rw [e, mul_zero])

theorem scale_ne {A : Signal} {c : ℂ} (h : A ≠ 0) (hc : c ≠ 0) : scale c A ≠ 0 := by
  intro e
  apply h
  funext x
  exact (mul_eq_zero.mp (show c * A x = 0 from congrFun e x)).resolve_left hc

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
