module

import Cyc22CenteredInversion
public import Cyc22RestProduct

/-! Modulate every term on the same physical row axis, without choosing a root. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide
  renaming evenWave → pair

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide
  renaming chi → w

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Modulated point mass at an affine image of a seed offset. -/
@[expose] noncomputable def atom (q : C22ProjectiveRoot) (y m k e : F) (b : ℂ) : Signal :=
  fun x => if y+m*e = x then b * capWave q (-(k*x)) else 0

/-- Six modulated atoms with coefficients from the seed product. -/
@[expose] noncomputable def packet (q : C22ProjectiveRoot) (y m k a : F) : Signal :=
  let s := sum3 q a
  let r := sum3 q (-a)
  let d := pair q a 5
  atom q y m k 6 1 +
  atom q y m k 3 (high s r d) +
  atom q y m k 2 (nextC s r d) +
  atom q y m k 1 (low s r d) +
  atom q y m k 0 (lower s r d) +
  atom q y m k (-1) (lastC s r d)

theorem atom_eval (q : C22ProjectiveRoot) (y m k e t : F) (b : ℂ) :
    ft q (atom q y m k e b) (k+t) =
      b * capWave q (t*y) * capWave q (t*m*e) := by
  rw [ft_wave, Finset.sum_eq_single (y+m*e)]
  · rw [atom, ite_eq_left rfl]
    rw [mul_assoc, mul_assoc, ← capWave_add, ← capWave_add]
    congr 2
    ring
  · intro r _ hr
    rw [atom, ite_eq_right hr.symm, zero_mul]
  · simp

theorem atom_turn (q : C22ProjectiveRoot) (y k : F) {m t u r : F} (h : t*m = u*r)
    (e : F) (n : ℕ) (he : e+1 = (n : F)) (b : ℂ) :
    w q u r * ft q (atom q y m k e b) (k+t) =
      capWave q (t*y) * b * w q u r ^ n := by
  have hx : w q u r * capWave q (t*m*e) = w q u r ^ n := by
    rw [wave_power, ← he]
    unfold w
    rw [← capWave_add, h]
    congr 1
    ring
  rw [atom_eval, ← hx]
  ring

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter.Seed
  renaming fourier_add → ft_plus

theorem packet_zero (q : C22ProjectiveRoot) (y k : F) {m t u r : F}
    (h : t*m = u*r) (hr : r ∈ plus) : ft q (packet q y m k u) (k+t) = 0 := by
  have hn : w q u r ≠ 0 := capWave_ne q _
  apply mul_left_cancel₀ hn
  calc
    _ = capWave q (t*y) *
        product (sum3 q u) (sum3 q (-u)) (pair q u 5) (w q u r) := by
      simp only [packet, ft_plus, mul_add]
      rw [atom_turn q y k h 6 7 (by decide), atom_turn q y k h 3 4 (by decide),
        atom_turn q y k h 2 3 (by decide), atom_turn q y k h 1 2 (by decide),
        atom_turn q y k h 0 1 (by decide), atom_turn q y k h (-1) 0 (by decide), expand]
      ring
    _ = _ := by rw [product_zero q u hr, mul_zero, mul_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed
