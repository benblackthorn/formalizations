module

public import ConductorDescent.Interval.ShortLengths
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Interval.SignedRows

/-!
# Rows before the two-cycle boundary

A vanishing row would supply its entire length in one subgroup at
every lag. A positive row has just one site outside a full cycle. Both
possibilities conflict with the two-cycle limits for the corrected lag.
The negative sum gives the unique normalization.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

variable {k p q : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}

/-- An odd completed length below three cycles, or any completed length
below two cycles, forces a normalized row into the prime alphabet. -/
theorem single_completion (ko : Odd k) (least : p = k.minFac)
    (size : Fintype.card G + 1 < 2 * p ∨
      (Odd (Fintype.card G + 1) ∧ Fintype.card G + 1 < 3 * p))
    (row : IsRow k A) (sum : rowSum A = -1) :
    (Fintype.card G + 1).Prime ∧ Fintype.card G + 1 ∣ k ∧ IsRow (Fintype.card G + 1) A := by
  let X := rowBag (completedRow A)
  have len : X.card = Fintype.card G + 1 := by rw [card_rowBag, Fintype.card_option]
  have cyc : Cycles k X := completed_cycles ko least (by omega) row sum
  have odd : Odd X.card := by
    rcases size with h | ⟨h, _⟩
    · exact cyc.odd_of_short ko (by omega) (by omega)
    · exact len.symm ▸ h
  obtain ⟨hp, hd, θ, _, eq⟩ := one_of_odd ko least cyc odd (by omega)
  rw [len] at hp hd eq
  have power (i : Option G) : completedRow A i ^ (Fintype.card G + 1) =
      θ ^ (Fintype.card G + 1) := by
    apply cycle_power hp
    rw [← eq]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
  refine ⟨hp, hd, fun x => (power (some x)).trans ?_⟩
  exact (power none).symm.trans (one_pow _)

/-- Every site contributes a product in the subgroup if the whole row
takes values there. -/
theorem all_products [Group G] (row : IsRow q A) (t : G) :
    powerCount q 1 (products t A) = Fintype.card G := by
  have each (x : G) : (A x * star (A (x * t))) ^ q = 1 :=
    letter_product_star (row x) (row (x * t))
  rw [products, powerCount_row]
  simp only [each, ite_true, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

variable [Group G]

/-- Swapping the two rows preserves the pooled right-lag equations. -/
theorem swap_pair (pair : (A, B) ∈ legendrePairs k G) : (B, A) ∈ legendrePairs k G :=
  ⟨pair.2.1, pair.1, swap_lags (A := A) (B := B) pair.2.2⟩

private theorem short_nonzero (ko : Odd k) (least : p = k.minFac)
    (n : 1 < Fintype.card G) (small : Fintype.card G + 1 < 2 * p)
    (pair : (A, B) ∈ legendrePairs k G) : rowSum A ≠ 0 := by
  intro zero
  have cyc := short_zero_cycles ko least _ (letters_rowBag A pair.1)
    (by rw [card_rowBag]; omega) zero
  obtain ⟨q, θ, qp, _, _, eq⟩ := cyc.one_if_short
    (by rw [card_rowBag]; omega) (by rw [card_rowBag]; omega)
  have len := congrArg Multiset.card eq
  rw [card_rowBag, card_cycleBag] at len
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp n
  obtain ⟨t, ne⟩ := exists_ne (1 : G)
  have low := overlap_bound ko.pos.ne' (A := A) pair.1 q (θ ^ q) t
  rw [eq, powerCount_cycle qp] at low
  have high := (short_lag_limit ko least small pair ne qp (by omega)).1
  rw [corrected_count] at high
  omega

private theorem positive_products (ko : Odd k) (least : p = k.minFac) (pp : p.Prime)
    (n : 1 < Fintype.card G) (small : Fintype.card G + 1 < 2 * p)
    (row : IsRow k A) (pos : rowSum A = 1) (t : G) :
    let q := Fintype.card G - 1
    q.Prime ∧ q ≤ powerCount q 1 (products t A) + 1 := by
  obtain ⟨Y, eq, letters, van⟩ := positive_remainder ko.pos least pp
    (small_for_positive ko least pp small.le) row pos
  have len := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_add, Multiset.card_singleton] at len
  have cyc := short_zero_cycles ko least Y letters (by omega) van
  obtain ⟨q, θ, qp, _, _, cy⟩ := cyc.one_if_short (by omega) (by omega)
  rw [cy, card_cycleBag] at len
  have low := overlap_bound ko.pos.ne' row q (θ ^ q) t
  rw [eq, cy, powerCount_add, powerCount_cycle qp] at low
  dsimp only
  rw [show Fintype.card G - 1 = q by omega]
  exact ⟨qp, by omega⟩

private theorem short_negative (ko : Odd k) (least : p = k.minFac) (pp : p.Prime)
    (n : 1 < Fintype.card G) (small : Fintype.card G + 1 < 2 * p)
    (pair : (A, B) ∈ legendrePairs k G)
    (sign : rowSum B = -1 ∨ rowSum B = 1) : rowSum A ≠ 1 := by
  intro pos
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp n
  obtain ⟨t, ne⟩ := exists_ne (1 : G)
  obtain ⟨qp, low⟩ := positive_products ko least pp n small (A := A) pair.1 pos t
  obtain ⟨high, cap⟩ := short_lag_limit ko least small pair ne qp (by omega)
  have := qp.two_le
  rw [corrected_count] at high
  rcases sign with neg | plus
  · obtain ⟨hp, _, row⟩ := single_completion ko least (.inl small) (A := B) pair.2.1 neg
    rw [corrected_count, corrected_count, all_products row t] at cap
    have := cap hp (by omega)
    omega
  · have := (positive_products ko least pp n small (A := B) pair.2.1 plus t).2
    omega

/-- For an odd alphabet of least prime p, if 1 < |G| and |G| + 1 < 2p,
each pair normalizes uniquely into the prime alphabet of order |G| + 1. -/
theorem short_normalization (hk : 1 < k) (ko : Odd k) (least : p = k.minFac)
    (n : 1 < Fintype.card G) (small : Fintype.card G + 1 < 2 * p)
    (pair : (A, B) ∈ legendrePairs k G) :
    (Fintype.card G + 1).Prime ∧ Fintype.card G + 1 ∣ k ∧
      ∃ a b : ℂ, IsUniqueNormalizingPhase k A a ∧ IsUniqueNormalizingPhase k B b ∧
        (phase a A, phase b B) ∈ normalizedPairs (Fintype.card G + 1) G := by
  have pp : p.Prime := least ▸ Nat.minFac_prime hk.ne'
  obtain ⟨a, ha, b, hb, norm, sa, sb⟩ := signed_pair ko pair
    (short_nonzero ko least n small pair) (short_nonzero ko least n small (swap_pair pair))
  have asum := sa.resolve_right (short_negative ko least pp n small norm sb)
  have bsum := sb.resolve_right (short_negative ko least pp n small (swap_pair norm) sa)
  obtain ⟨prime, dvd, ra⟩ := single_completion ko least (.inl small) norm.1 asum
  obtain ⟨_, _, rb⟩ := single_completion ko least (.inl small) norm.2.1 bsum
  exact ⟨prime, dvd, a, b, unique_phase ha asum, unique_phase hb bsum,
    ⟨ra, rb, norm.2.2⟩, asum, bsum⟩

end ConductorDescent.Interval
