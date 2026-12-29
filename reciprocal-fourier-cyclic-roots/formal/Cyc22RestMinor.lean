module

import Cyc22SixSingleCircle
public import Cyc22RestInversion

/-! Two distinct hole rows force proportionality to the actual three cofactors. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle
  renaming wave_separates → wave_inj

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Difference of waves at opposite scaled displacements. -/
@[expose] noncomputable def minor (q : C22ProjectiveRoot) (a i j : F) : ℂ :=
  capWave q (a*(i-j)) - capWave q (a*(j-i))

theorem minor_live (q : C22ProjectiveRoot) {a i j : F} (ha : a ≠ 0) (hij : i ≠ j) :
    minor q a i j ≠ 0 := by
  intro h
  have he := mul_left_cancel₀ ha (wave_inj q (sub_eq_zero.mp h))
  have hp : 2*(i-j) = 0 := by
    calc
      _ = (i-j)-(j-i) := by ring
      _ = 0 := sub_eq_zero.mpr he
  exact (mul_ne_zero (by decide : (2 : F) ≠ 0) (sub_ne_zero.mpr hij)) hp

theorem minor_as (q : C22ProjectiveRoot) (a i j : F) :
    minor q a i j = capWave q (i*a)*capWave q (-(j*a)) -
      capWave q (j*a)*capWave q (-(i*a)) := by
  unfold minor
  rw [← capWave_add, ← capWave_add]
  congr 2 <;> ring

theorem linear_holes {q : C22ProjectiveRoot} {a i j k : F} {L M N : ℂ}
    (h : raySum q i j k L M N (-a) = 0)
    (g : raySum q i j k L M N a = 0) :
    minor q a i j * L = N * minor q a j k ∧
    minor q a i j * M = N * minor q a k i := by
  have hr (x : F) : -(x*(-a)) = x*a := by ring
  constructor
  · apply sub_eq_zero.mp
    calc
      _ = capWave q (-(j*a))*raySum q i j k L M N (-a) -
          capWave q (j*a)*raySum q i j k L M N a := by
        rw [minor_as, minor_as]
        simp only [raySum, hr]
        ring
      _ = 0 := by rw [h, g]; ring
  · apply sub_eq_zero.mp
    calc
      _ = capWave q (i*a)*raySum q i j k L M N a -
          capWave q (-(i*a))*raySum q i j k L M N (-a) := by
        rw [minor_as, minor_as]
        simp only [raySum, hr]
        ring
      _ = 0 := by rw [h, g]; ring

theorem signed_phase (q : C22ProjectiveRoot) (a i j k t v : F) :
    capWave q (t*v + ray a i j k v) - capWave q (t*v + ray (-a) i j k v) =
      minor q a j k * capWave q (-(i*v)) * capWave q (t*v) := by
  unfold minor ray
  rw [sub_mul, sub_mul]
  simp only [← capWave_add]
  congr 2 <;> ring

theorem phase_gap (q : C22ProjectiveRoot) (a i j k t v : F) :
    gap (capWave q) a i j k t v = raySum q i j k
      (minor q a j k) (minor q a k i) (minor q a i j) v * capWave q (t*v) := by
  unfold gap turn triple raySum
  rw [add_mul, add_mul, ← signed_phase, ← signed_phase, ← signed_phase]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
