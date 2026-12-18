module

import ConductorDescent.Interval.AtomSizes
public import ConductorDescent.Interval.Upper.PositiveBounds

/-!
# Only two possible larger lengths

Four cycles provide at most 68 entries and at least 70 are
needed. Thus the excess four entries are the product of the
number of larger cycles and the difference of the lengths.
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range Assembly

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

theorem options {i : ℕ} (rp : r.Prime) (qp : q.Prime)
    (lo : 11 ≤ r) (high : r < 17) (low : 11 ≤ q) (hi : q ≤ 17) (cap : i + j ≤ 6)
    (total : 2 * (3 * r + 2) = i * r + j * q) :
    (r = 11 ∧ q = 13 ∧ i = 4 ∧ j = 2) ∨ (r = 13 ∧ q = 17 ∧ i = 5 ∧ j = 1) := by
  rcases Atom.orders rp lo high.le with rfl | rfl | rfl <;>
    rcases Atom.orders qp low hi with rfl | rfl | rfl <;> omega

variable [Group G]

theorem positive_lag_options (b : Bounds k p G) (pair : (A, B) ∈ legendrePairs k G)
    (rp : r.Prime) (rd : r ∣ k) (plus : Plus k r A) (other : Plus k r B)
    (odd : Odd (Fintype.card G + 1)) (len : Fintype.card G = 3 * r + 1)
    (high : r < 17) {t : G} (ne : t ≠ 1) :
    ∃ q Y Z i j, Nat.Prime q ∧ q ∣ k ∧ rowBag (correctedList A B t) = Y + Z ∧
      Uniform k r Y ∧ Uniform k q Z ∧ Y.card = i * r ∧ Z.card = j * q ∧
      ((r = 11 ∧ q = 13 ∧ i = 4 ∧ j = 2) ∨ (r = 13 ∧ q = 17 ∧ i = 5 ∧ j = 1)) := by
  have few := positive_power_bound b pair rp plus other len t
  have size : (rowBag (correctedList A B t)).card = 2 * (3 * r + 2) := by
    rw [corrected_length, len, Nat.add_assoc]
  have strict := strict_length b odd
  obtain ⟨q, Y, Z, i, j, qp, qd, _, cap, le, split, u, v, yh, zj, total⟩ :=
    split_positive b rp rd (b.lists pair t ne) size (by omega) few
  exact ⟨q, Y, Z, i, j, qp, qd, split, u, v, yh, zj,
    options rp qp (b.lo.trans (b.low rp rd)) high (b.lo.trans (b.low qp qd))
      (le.trans few) cap total⟩

end ConductorDescent.Interval.Upper
