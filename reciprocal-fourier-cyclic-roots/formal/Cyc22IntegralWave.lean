module

public import Cyc22IntegralDivision
public import Cyc22IntegralDualCore
public import Cyc22CapWave

/-! The retained rows evaluated on the very same complex CRT character. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

variable {Z : Keys}

theorem lower (u : IntegralDual Z) {r : ℕ} (hr : r < Z.card) :
    ∀ k < r, moments Z (u.mu r) k = 0 := by
  intro k hk
  exact (u.low r hr k (lt_trans hk hr)).trans (ite_eq_right (ne_of_gt hk))

/-- Divided dual row at a valid index and zero outside the row range. -/
@[expose] noncomputable def row (u : IntegralDual Z) (r : ℕ) (y : F) : ℤ[X] :=
  if h : r < Z.card then divided (lower u h) y else 0

theorem row_eq (u : IntegralDual Z) {r : ℕ} (hr : r < Z.card) (y : F) :
    raw Z (u.mu r) y = X ^ r * row u r y := by
  rw [row, dite_eq_left hr]
  exact raw_eq (lower u hr) y

theorem row_top (u : IntegralDual Z) {r : ℕ} (hr : r < Z.card) (y : F) :
    (r.factorial : ℤ) * (row u r y).coeff 0 = (y.val : ℤ) ^ r * u.D := by
  rw [row, dite_eq_left hr, divided_top, moments, u.low r hr r hr, ite_eq_left rfl]

/-- Ring homomorphism evaluating integer polynomials at the given element. -/
@[expose] noncomputable def atInt {R : Type} [CommRing R] (t : R) : ℤ[X] →+* R :=
  eval₂RingHom (Int.castRingHom R) t

theorem atInt_C {R : Type} [CommRing R] (t : R) (m : ℤ) :
    atInt t (C m) = (m : R) := by
  change eval₂ (Int.castRingHom R) t (C m) = _
  rw [eval₂_C]; rfl

theorem variable_at {R : Type} [CommRing R] (t : R) : atInt t X = t := by
  change eval₂ (Int.castRingHom R) t X = _
  rw [eval₂_X]

theorem wave_pow (q : C22ProjectiveRoot) (n : ℕ) :
    capWave q 1 ^ n = capWave q (n : F) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, capWave_zero]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, capWave_add]

theorem wave_row (q : C22ProjectiveRoot) (u : IntegralDual Z)
    {r : ℕ} (hr : r < Z.card) (y : F) :
    (capWave q 1 - 1) ^ r * atInt (capWave q 1 - 1) (row u r y) =
      ∑ x ∈ Z, (u.mu r x : ℂ) * capWave q (y * x) := by
  have e := congrArg (atInt (capWave q 1 - 1)) (row_eq u hr y)
  rw [map_mul, map_pow, variable_at] at e
  rw [← e, raw, map_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [map_mul, atInt_C, kernel, map_pow, map_add, map_one, variable_at,
    show 1 + (capWave q 1 - 1) = capWave q 1 by ring, wave_pow, Nat.cast_mul,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm x y]

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
