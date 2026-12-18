module

public import ConductorDescent.Further.Range.Normalization
public import ConductorDescent.Interval.AssemblyConclusion
import ConductorDescent.Interval.EndpointRows
import ConductorDescent.Interval.SignedRows

/-!
# Length estimates in the four-cycle interval

The internal length bound applies to corrected lists at nonidentity
lags and to rows after removing a one for a positive sum or adding a
one for a negative sum.
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range Assembly

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

/-- Common hypotheses for the upper interval, including its last order. -/
structure Bounds (k p : ℕ) (G : Type u) [Fintype G] : Prop where
  hk : 1 < k
  least : p = k.minFac
  lo : 11 ≤ p
  size : 1 < Fintype.card G
  hi : Fintype.card G + 1 ≤ 4 * p

namespace Bounds

variable (b : Bounds k p G)
include b

theorem odd : Odd k := odd_of_least b.least (by have := b.lo; omega)

theorem prime : p.Prime := b.least ▸ Nat.minFac_prime b.hk.ne'

theorem pd : p ∣ k := b.least ▸ Nat.minFac_dvd _

theorem low (rp : r.Prime) (rd : r ∣ k) : p ≤ r :=
  b.least.trans_le (Nat.minFac_le_of_dvd rp.two_le rd)

theorem short : 2 * (Fintype.card G + 1) < p ^ 2 := by
  have lt : 8 * p < p * p :=
    Nat.mul_lt_mul_of_pos_right (by have := b.lo; omega) b.prime.pos
  rw [sq]
  have := b.hi
  omega

theorem positive (row : IsRow k A) (sum : rowSum A = 1) :
    ∃ X, rowBag A = {1} + X ∧ Cycles k X ∧ Fintype.card G = X.card + 1 := by
  obtain ⟨X, eq, letters, van⟩ := positive_remainder b.odd.pos b.least b.prime
    (positive_small b.odd b.least b.short) row sum
  have sz := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_add, Multiset.card_singleton, Nat.add_comm] at sz
  have short := b.short
  exact ⟨X, eq, cycles_below_threshold b.odd.pos letters (threshold b.least (by omega)) van, sz⟩

variable [Group G]

theorem lists (pair : (A, B) ∈ legendrePairs k G) :
    ∀ t, t ≠ 1 → Cycles k (rowBag (correctedList A B t)) :=
  fun _ ne => corrected_cycles_of_bound b.odd.pos (threshold b.least b.short) pair ne

theorem positive_short (pair : (A, B) ∈ legendrePairs k G)
    (rp : r.Prime) (rd : r ∣ k)
    (plus : Plus k r A) (other : Plus k r B) (len : Fintype.card G = 2 * r + 1) : False := by
  obtain ⟨S, o, ho, cs, ls, _⟩ := plus.labels rp (dvd_refl r) len
  obtain ⟨T, e, he, ct, lt, _⟩ := other.labels rp (dvd_refl r) len
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp b.size
  obtain ⟨t, ne⟩ := exists_ne (1 : G)
  have few : (powerImage r (rowBag (correctedList A B t))).card < p := by
    have left := two_outside (A := A) b.hk.ne_zero pair.1 fixed_one
      (left_ratios (T := T)) ho ls t
    have right := two_outside (A := B) b.hk.ne_zero pair.2.1 fixed_one
      (right_ratios (S := S)) he lt t
    have cap : (fixed S T).card ≤ 5 := fixed_card cs ct
    have le := image_card r (fixed S T) (rowBag (correctedList A B t))
    rw [outside_lag _ fixed_one] at le
    have := b.lo
    omega
  have same : Uniform k r (rowBag (correctedList A B t)) :=
    of_unique (b.lists pair t ne) (fun q qp qd _ ha sub =>
      (Nat.prime_dvd_prime_iff_eq qp rp).mp (force_prime b.hk.ne_zero b.least few qp qd ha sub))
  have dv := same.divides
  rw [corrected_length, len, show 2 * (2 * r + 1 + 1) = 4 * r + 4 by omega] at dv
  have small := Nat.le_of_dvd (by decide : 0 < 4)
    ((Nat.dvd_add_iff_right (dvd_mul_left r 4)).mpr dv)
  have rmin := b.lo
  have := b.low rp rd
  omega

end Bounds

end ConductorDescent.Interval.Upper
