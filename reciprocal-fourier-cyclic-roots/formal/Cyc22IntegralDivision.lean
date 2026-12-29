module

public import Cyc22IntegralPascal

/-! Integer division in the source polynomial, before any nilpotent substitution. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

/-- Polynomial kernel summed against integer weights on the chosen sites. -/
@[expose] noncomputable def raw (Z : Keys) (m : F → ℤ) (y : F) : ℤ[X] :=
  ∑ x ∈ Z, C (m x) * kernel (x.val * y.val)

theorem raw_coeff (Z : Keys) (m : F → ℤ) (y : F) (j : ℕ) :
    (raw Z m y).coeff j = layer Z m y 0 j := by
  induction Z using Finset.induction_on with
  | empty => simp [raw, layer]
  | @insert x Z hx ih =>
    unfold raw layer at ih ⊢
    rw [Finset.sum_insert hx, Finset.sum_insert hx, coeff_add, coeff_C_mul, ih,
      pow_zero, mul_one]

theorem raw_dvd {Z : Keys} {m : F → ℤ} {r : ℕ}
    (h : ∀ k < r, moments Z m k = 0) (y : F) : X ^ r ∣ raw Z m y := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [raw_coeff]
  exact layer_low h y 0 j (by omega)

/-- Chosen quotient of the raw polynomial by its certified divisor. -/
@[expose] noncomputable def divided {Z : Keys} {m : F → ℤ} {r : ℕ}
    (h : ∀ k < r, moments Z m k = 0) (y : F) : ℤ[X] :=
  Classical.choose (raw_dvd h y)

theorem raw_eq {Z : Keys} {m : F → ℤ} {r : ℕ}
    (h : ∀ k < r, moments Z m k = 0) (y : F) :
    raw Z m y = X ^ r * divided h y :=
  Classical.choose_spec (raw_dvd h y)

theorem move_degree {R : Type} [CommRing R] (P : R[X]) (r j : ℕ) :
    (X ^ r * P).coeff (j + r) = P.coeff j := by
  induction r with
  | zero => rw [pow_zero, one_mul, Nat.add_zero]
  | succ r ih =>
    rw [pow_succ, mul_right_comm, Nat.add_succ, coeff_mul_X, ih]

theorem divided_top {Z : Keys} {m : F → ℤ} {r : ℕ}
    (h : ∀ k < r, moments Z m k = 0) (y : F) :
    (r.factorial : ℤ) * (divided h y).coeff 0 = (y.val : ℤ) ^ r * moments Z m r := by
  have e := layer_top h y 0 r (Nat.zero_add r)
  rw [← raw_coeff, raw_eq h] at e
  have d := move_degree (divided h y) r 0
  rw [Nat.zero_add] at d
  rwa [d] at e

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
