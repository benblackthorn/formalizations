module

public import Cyc22IntegralAnnul

/-! Specialize the ten-fold divisibility, including the constant test for a unit pivot. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

theorem vanish_at_zero (q : C22ProjectiveRoot) {P : ℤ[X]}
    (hz : atInt (capWave q 1 - 1) P = 0) : atInt (0 : F) P = 0 := by
  obtain ⟨Q, he⟩ := divided_annul q hz
  let f : F[X] →+* F := eval₂RingHom (RingHom.id F) 0
  have hx : f X = 0 := by
    change eval₂ (RingHom.id F) 0 X = 0
    rw [eval₂_X]
  have e := congrArg f he
  rw [map_atInt, map_mul, map_pow, hx, zero_pow (by decide : 10 ≠ 0), zero_mul] at e
  exact e

theorem nonzero_of_residue (q : C22ProjectiveRoot) {P : ℤ[X]}
    (hp : atInt (0 : F) P ≠ 0) : atInt (capWave q 1 - 1) P ≠ 0 :=
  fun hz => hp (vanish_at_zero q hz)

theorem substitute (q : C22ProjectiveRoot) {P : ℤ[X]}
    (hz : atInt (capWave q 1 - 1) P = 0) {t : F[X]} (ht : X ∣ t) :
    (X : F[X]) ^ 10 ∣ atInt t P := by
  obtain ⟨Q, he⟩ := divided_annul q hz
  let f : F[X] →+* F[X] := eval₂RingHom (C : F →+* F[X]) t
  have hx : f X = t := by
    change eval₂ (C : F →+* F[X]) t X = t
    rw [eval₂_X]
  have e := congrArg f he
  rw [map_atInt, map_mul, map_pow, hx] at e
  obtain ⟨a, ha⟩ := ht
  refine ⟨a ^ 10 * f Q, ?_⟩
  calc
    _ = t ^ 10 * f Q := e
    _ = _ := by rw [ha, mul_pow, mul_assoc]

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
