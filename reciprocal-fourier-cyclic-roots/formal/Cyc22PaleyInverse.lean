module

public import Cyc22PaleyFibre
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Inverse of the positive q¹² transform on the actual residue labels. -/
@[expose] def inverseWord (q : C22ProjectiveRoot) (W : Signal) (x : F) : ℂ :=
  (11 : ℂ)⁻¹ * ∑ r : F, W r * capWave q (-(r*x))

private theorem inverse_column (q : C22ProjectiveRoot) (W : Signal) (r : F) :
    (∑ u : F, (∑ k : F, W k * capWave q (-(k*u))) * capWave q (r*u)) = W r * 11 := by
  have hw (u k : F) : W k * capWave q (-(k*u)) * capWave q (r*u) =
      W k * capWave q (u*(r-k)) := by
    rw [mul_assoc,← capWave_add,show -(k*u)+r*u = u*(r-k) by ring]
  simp only [Finset.sum_mul,hw]
  rw [Finset.sum_comm]
  calc
    _ = ∑ u : F, W r * capWave q (u*(r-r)) := by
      refine Finset.sum_eq_single r ?_ (fun hn => (hn (Finset.mem_univ _)).elim)
      intro k _ hk
      rw [← Finset.mul_sum,capWave_sum q (sub_ne_zero.mpr (Ne.symm hk)),mul_zero]
    _ = _ := by
      simp only [sub_self,mul_zero,capWave_zero,mul_one,Finset.sum_const,Finset.card_univ,
        ZMod.card,nsmul_eq_mul]
      ring

theorem ft_inverseWord (q : C22ProjectiveRoot) (W : Signal) (r : F) :
    ft q (inverseWord q W) r = W r := by
  rw [ft_wave]
  simp only [inverseWord,mul_assoc (11 : ℂ)⁻¹,← Finset.mul_sum]
  rw [inverse_column q W r]
  ring

/-- Shift after synthesis rather than separately shifting either
column mask or the missing majority sites. -/
theorem inverse_shift (q : C22ProjectiveRoot) (W : Signal) (h x : F) :
    inverseWord q W x * capWave q (h*x) * 11 =
      ∑ r : F, W r * capWave q ((h-r)*x) := by
  have he (r : F) : W r * capWave q (-(r*x)) * capWave q (h*x) =
      W r * capWave q ((h-r)*x) := by
    rw [mul_assoc,← capWave_add,show -(r*x)+h*x = (h-r)*x by ring]
  rw [inverseWord,mul_assoc (11 : ℂ)⁻¹,Finset.sum_mul]
  simp only [he]
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
