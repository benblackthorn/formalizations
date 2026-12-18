module

public import ConductorDescent.Further.Range.FullBlocks
import ConductorDescent.Interval.SignedRows
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.ShortRows
import ConductorDescent.Interval.EndpointRows
import ConductorDescent.SmallNorm.Nonzero

/-!
# The two signed alternatives for a row

Adjoin one to a row of sum minus one. Remove a genuine occurrence
of one from a row of sum one. Each resulting bag splits into cycles
of a single prime length, which may initially depend on the row.
-/

public section

namespace ConductorDescent.Further.Range

open Boundary ConductorDescent.Interval

universe u

variable {k p q r h : ℕ} {G : Type u} {A B : G → ℂ} {X Y : Multiset ℂ}

variable [Fintype G]

theorem threshold (least : p = k.minFac) {n : ℕ} (small : n < p ^ 2) :
    BelowThreshold k n := by
  intro a b c ap _ _ dv _ _ ab _
  have low : p ≤ a := least ▸ Nat.minFac_le_of_dvd ap.two_le dv
  have bound : p * p ≤ a * (b - 1) := Nat.mul_le_mul low (by omega)
  rw [sq] at small
  omega

theorem positive_small (ko : Odd k) (least : p = k.minFac)
    (small : 2 * (Fintype.card G + 1) < p ^ 2)
    (q : ℕ) (next : NextPrime k p q) : Fintype.card G < (p - 1) * (q - 1) := by
  obtain ⟨_, a⟩ := ko.of_dvd_nat (least ▸ Nat.minFac_dvd k : p ∣ k)
  obtain ⟨_, b⟩ := ko.of_dvd_nat next.dvd
  have pq := next.lt
  have prod : (p - 1) * (p + 1) ≤ (p - 1) * (q - 1) := Nat.mul_le_mul le_rfl (by omega)
  rw [Nat.sub_mul, one_mul, Nat.mul_add, mul_one] at prod
  rw [sq] at small
  omega

/-- A negative row has a marked block. A positive row has a singleton instead. -/
@[expose]
def Minus (k q : ℕ) (A : G → ℂ) : Prop :=
  rowSum A = -1 ∧ Uniform k q (rowBag (completedRow A))

/-- The row sums to one and removing a single one leaves a union of cycles of length `q`. -/
@[expose]
def Plus (k q : ℕ) (A : G → ℂ) : Prop :=
  rowSum A = 1 ∧ ∃ X : Multiset ℂ, rowBag A = {1} + X ∧ Uniform k q X

theorem Minus.length (h : Minus k q A) : q ∣ Fintype.card G + 1 := by
  simpa only [card_rowBag, Fintype.card_option] using h.2.divides

theorem Plus.length (h : Plus k q A) : q ∣ Fintype.card G - 1 := by
  obtain ⟨_, X, eq, hx⟩ := h
  have size := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_add, Multiset.card_singleton] at size
  rw [show Fintype.card G - 1 = X.card by omega]
  exact hx.divides

variable [Group G]

theorem list_limits (ko : Odd k) (least : p = k.minFac) (lo : 11 ≤ p)
    (small : InPrimaryRange p (Fintype.card G + 1))
    (pair : (A, B) ∈ legendrePairs k G) : Limits k p A B :=
  ⟨ko, least, lo, small, pair.1, fun _ ne =>
    corrected_cycles_of_bound ko.pos (threshold least (small.short lo)) pair ne⟩

theorem alternatives (lim : Limits k p A B) (pp : p.Prime) (size : 1 < Fintype.card G)
    (sign : rowSum A = -1 ∨ rowSum A = 1) :
    ∃ q, Nat.Prime q ∧ q ∣ k ∧ (Minus k q A ∨ Plus k q A) := by
  have bound := lim.small.short lim.lo
  rcases sign with minus | plus
  · obtain ⟨letters, zero⟩ := completed_zero lim.row minus
    have small : (rowBag (completedRow A)).card < p ^ 2 := by
      rw [card_rowBag, Fintype.card_option]
      omega
    obtain ⟨q, qp, dv, cyc⟩ := completed_blocks_uniform lim
      (cycles_below_threshold lim.odd.pos (letters_rowBag _ letters)
        (threshold lim.least small) zero)
    exact ⟨q, qp, dv, .inl ⟨minus, cyc⟩⟩
  obtain ⟨Y, eq, letters, zero⟩ := positive_remainder lim.odd.pos lim.least pp
    (positive_small lim.odd lim.least bound) lim.row plus
  have sz := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_add, Multiset.card_singleton] at sz
  obtain ⟨q, qp, dv, cyc⟩ := full_blocks lim
    (cycles_below_threshold lim.odd.pos letters (threshold lim.least (by omega)) zero)
    (by omega) (by rw [eq]; exact le_add_self)
  exact ⟨q, qp, dv, .inr ⟨plus, Y, eq, cyc⟩⟩

theorem signed_inputs (hk : 1 < k) (least : p = k.minFac) (lo : 11 ≤ p)
    (pair : (A, B) ∈ legendrePairs k G) :
    ∃ a ∈ roots k, ∃ b ∈ roots k, (phase a A, phase b B) ∈ legendrePairs k G ∧
      (rowSum (phase a A) = -1 ∨ rowSum (phase a A) = 1) ∧
      (rowSum (phase b B) = -1 ∨ rowSum (phase b B) = 1) :=
  signed_pair (odd_of_least least (by omega)) pair
    (SmallNorm.nonzero hk least lo pair) (SmallNorm.nonzero hk least lo (swap_pair pair))


end ConductorDescent.Further.Range
