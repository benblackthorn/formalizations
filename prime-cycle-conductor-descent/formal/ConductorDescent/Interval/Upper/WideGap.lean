module

public import ConductorDescent.Interval.Upper.Regular
import Mathlib.Tactic.Linarith

/-!
# The rectangle cost below three blocks and at large primes
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range Assembly

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

private theorem gap {H : ℕ} (lo : 11 ≤ p) (hi : H < 4 * p)
    (wide : 17 ≤ p ∨ H < 3 * p) :
    (2 * (H / p) - 2) * (H - 2) ≤ (p - 2) * (p + 1) := by
  have pos : 0 < p := by omega
  rcases wide with large | small
  · have h := (Nat.div_lt_iff_lt_mul pos).mpr hi
    refine (Nat.mul_le_mul (show 2 * (H / p) - 2 ≤ 4 by omega)
      (show H - 2 ≤ 4 * p - 3 by omega)).trans ?_
    zify [show 2 ≤ p by omega, show 3 ≤ 4 * p by omega]
    nlinarith only [sq_nonneg ((p : ℤ) - 17), large]
  have h := (Nat.div_lt_iff_lt_mul pos).mpr small
  refine (Nat.mul_le_mul (show 2 * (H / p) - 2 ≤ 2 by omega)
    (show H - 2 ≤ 3 * p by omega)).trans ?_
  zify [show 2 ≤ p by omega]
  nlinarith only [sq_nonneg ((p : ℤ) - 11), lo]

theorem strict_length (b : Bounds k p G) (odd : Odd (Fintype.card G + 1)) :
    Fintype.card G + 1 < 4 * p := by
  obtain ⟨i, hi⟩ := odd
  have := b.hi
  omega

variable [Group G]

theorem wide_regular (b : Bounds k p G) (pair : (A, B) ∈ legendrePairs k G)
    (odd : Odd (Fintype.card G + 1)) (wide : 17 ≤ p ∨ Fintype.card G + 1 < 3 * p) :
    Regular k A := by
  intro q r a c U qp qd rp rd ha hc sub part count
  by_contra diff
  have lo := b.lo
  have first := b.low qp qd
  have second := b.low rp rd
  have cut := crossing_limit b.odd b.least pair.1 (b.lists pair) qp rp diff ha hc sub part le_rfl
    (by omega) (by rw [card_cycleBag]; omega)
  rw [card_cycleBag] at cut
  obtain ⟨i, hi⟩ := b.odd.of_dvd_nat qd
  obtain ⟨j, hj⟩ := b.odd.of_dvd_nat rd
  refine cut.not_ge ((gap lo (strict_length b odd) wide).trans ?_)
  rcases lt_or_gt_of_ne diff with l | g
  · exact Nat.mul_le_mul (by omega) (by omega)
  refine le_trans ?_ (Nat.mul_le_mul (show p ≤ U.card - 1 by omega)
    (show p - 1 ≤ r - 1 by omega))
  zify [show 2 ≤ p by omega, show 1 ≤ p by omega]
  nlinarith

end ConductorDescent.Interval.Upper
