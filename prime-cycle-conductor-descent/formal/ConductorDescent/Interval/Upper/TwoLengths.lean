module

public import ConductorDescent.Interval.Upper.Bounds
import Mathlib.Tactic.Linarith

/-!
# A row with just two blocks

Each crossing of composite order or value one needs an unreserved
cycle. Two different prime lengths would use more cycles than all
the corrected lags together permit, even at the last order.
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range Assembly

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

private theorem two_gap {H m n p : ℕ} (lo : 11 ≤ p) (hi : H ≤ 4 * p)
    (l : p - 1 ≤ m) (r : p - 1 ≤ n) (short : H ≤ m + n + 2) :
    (2 * (H / p) - 2) * (H - 2) ≤ (m - 1) * (n - 1) := by
  have bound : H / p ≤ 4 := by
    have : H / p < 5 := (Nat.div_lt_iff_lt_mul (show 0 < p by omega)).mpr (by omega)
    omega
  have cut : (p - 2) * (H - p - 2) ≤ (m - 1) * (n - 1) := by
    by_cases small : H < p + 2
    · simp [show H - p - 2 = 0 by omega]
    zify [show 2 ≤ p by omega, show p ≤ H by omega, show 2 ≤ H - p by omega,
      show 1 ≤ m by omega, show 1 ≤ n by omega]
    nlinarith only [mul_nonneg (show 0 ≤ (m : ℤ) - p + 1 by omega)
        (show 0 ≤ (n : ℤ) - p + 1 by omega),
      mul_le_mul_of_nonneg_left (show (H : ℤ) ≤ m + n + 2 by omega)
        (show 0 ≤ (p : ℤ) - 2 by omega)]
  have gap := Nat.mul_le_mul (show p - 2 ≤ m - 1 by omega) (show p - 2 ≤ n - 1 by omega)
  by_cases low : H < 3 * p
  · have small := (Nat.div_lt_iff_lt_mul (show 0 < p by omega)).mpr low
    have cap := Nat.mul_le_mul (show 2 * (H / p) - 2 ≤ 2 by omega)
      (show H - 2 ≤ 3 * p by omega)
    refine cap.trans (le_trans ?_ gap)
    zify [show 2 ≤ p by omega]
    nlinarith only [sq_nonneg ((p : ℤ) - 11), lo]
  by_cases high : H < 4 * p
  · have small := (Nat.div_lt_iff_lt_mul (show 0 < p by omega)).mpr high
    have cap := Nat.mul_le_mul (show 2 * (H / p) - 2 ≤ 4 by omega)
      (show H - 2 ≤ 4 * p by omega)
    refine cap.trans (le_trans ?_
      ((Nat.mul_le_mul_left _ (show 2 * p - 2 ≤ H - p - 2 by omega)).trans cut))
    zify [show 2 ≤ p by omega, show 2 ≤ 2 * p by omega]
    nlinarith only [sq_nonneg ((p : ℤ) - 11), lo]
  have cap := Nat.mul_le_mul (show 2 * (H / p) - 2 ≤ 6 by omega) (show H - 2 ≤ 4 * p by omega)
  refine cap.trans (le_trans ?_
    ((Nat.mul_le_mul_left _ (show 3 * p - 2 ≤ H - p - 2 by omega)).trans cut))
  zify [show 2 ≤ p by omega, show 2 ≤ 3 * p by omega]
  nlinarith only [sq_nonneg ((p : ℤ) - 11), lo]

variable [Group G]

theorem two_lengths (b : Bounds k p G) (pair : (A, B) ∈ legendrePairs k G)
    (qp : q.Prime) (qd : q ∣ k) (rp : r.Prime) (rd : r ∣ k)
    {a c : ℂ} (ha : a ∈ roots k) (hc : c ∈ roots k)
    (sub : X + Y ≤ rowBag A) (left : X ≤ cycleBag q a) (right : Y ≤ cycleBag r c)
    (l : q ≤ X.card + 1) (rgt : r ≤ Y.card + 1)
    (all : Fintype.card G ≤ X.card + Y.card + 1) : q = r := by
  by_contra diff
  have lo := b.lo
  have first := b.low qp qd
  have second := b.low rp rd
  have cut := crossing_limit b.odd b.least pair.1 (b.lists pair) qp rp diff ha hc sub left right
    (by omega) (by omega)
  exact cut.not_ge (two_gap lo b.hi (by omega) (by omega) (by omega))

end ConductorDescent.Interval.Upper
