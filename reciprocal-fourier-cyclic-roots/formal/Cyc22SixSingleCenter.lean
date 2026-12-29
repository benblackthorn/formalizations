module

public import Cyc22SixSingleChannels

/-! Retain the positive exponent and untwist the two actual affine row shifts. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable (q : C22ProjectiveRoot) {M : Finset F} {A B : F → ℂ}

/-- The majority coefficients in residue-minus-y coordinates. -/
@[expose] noncomputable def centre (q : C22ProjectiveRoot) (y z : F)
    (A : F → ℂ) (r : F) : ℂ := A r * capWave q ((r-y)*z)

/-- Shared coefficient multiplied by the minor parity sign. -/
@[expose] noncomputable def shared (β : Fin 2) (y : F) (B : F → ℂ) : ℂ :=
  (-1 : ℂ)^β.val * B y

/-- Shifted coefficient modulated by the gap phase and the minor parity sign. -/
@[expose] noncomputable def side (q : C22ProjectiveRoot) (β : Fin 2) (y k z : F)
    (B : F → ℂ) : ℂ := (-1 : ℂ)^β.val * B (y+k) * capWave q (k*z)

private theorem ft_inside (h : Within M A) (v : F) :
    ft q A v = ∑ r ∈ M, A r * capWave q (v*r) := by
  rw [ft_wave]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro r _ hr
  have hz : A r = 0 := Classical.byContradiction (fun hn => hr (h r hn))
  rw [hz, zero_mul]

theorem centred_majority (h : Within M A) (y z v : F) :
    ft q A v = capWave q (v*y) * signal q M y (centre q y z A) (v-z) := by
  rw [ft_inside q h, signal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have he : capWave q (v*r) = capWave q (v*y) * capWave q ((r-y)*z) *
      capWave q ((v-z)*(r-y)) := by
    rw [← capWave_add, ← capWave_add]
    congr 1
    ring
  rw [he, centre]
  ring

private theorem minority_sign (β s : Fin 2) :
    (1 - 2 * colourBit β s) * (-1 : ℂ)^β.val = (-1 : ℂ)^s.val := by
  fin_cases β <;> fin_cases s <;> norm_num [colourBit]

theorem centred_minority {y k : F} (hk : k ≠ 0) (h : Within {y,y+k} B)
    (β s : Fin 2) (z v : F) :
    (-1 : ℂ)^s.val * ft q B v =
      capWave q (v*y) * ((1 - 2*colourBit β s) *
        (shared β y B + side q β y k z B * capWave q ((v-z)*k))) := by
  have hne : y ≠ y+k := fun he => hk (add_left_cancel ((add_zero y).trans he)).symm
  have he : capWave q (v*(y+k)) =
      capWave q (v*y) * capWave q (k*z) * capWave q ((v-z)*k) := by
    rw [← capWave_add, ← capWave_add]
    congr 1
    ring
  rw [ft_inside q h, Finset.sum_pair hne, he, ← minority_sign β s, shared, side]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
