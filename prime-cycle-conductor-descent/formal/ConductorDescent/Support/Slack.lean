module

public import ConductorDescent.Statements.RangeCounts
import ConductorDescent.Support.Cycles.Lists
import ConductorDescent.Interval.PackSize
import ConductorDescent.Further.Bounds
import ConductorDescent.Further.Range.Alternatives
import ConductorDescent.Interval.ShortRows
import ConductorDescent.Interval.EndpointRows

/-!
# Keeping the phases and lengths in the primary range
-/

public section

namespace ConductorDescent

open Boundary ConductorDescent.Interval Interval.Time Further.Range Finset
open scoped Classical

universe u

variable {k p r : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

private theorem split_signed (lim : Limits k p A B) (pp : p.Prime)
    (size : 1 < Fintype.card G) (sign : rowSum A = -1 ∨ rowSum A = 1) :
    ∃ U, SignedPacking k A U := by
  obtain ⟨q, _, _, h⟩ := alternatives lim pp size sign
  rcases h with ⟨neg, cyc⟩ | ⟨pos, X, eq, cyc⟩
  · obtain ⟨U, cov⟩ := cyc.cycles.decomposes
    exact ⟨U, Or.inl ⟨neg, cov⟩⟩
  obtain ⟨U, cov⟩ := cyc.cycles.decomposes
  rw [Multiset.singleton_add] at eq
  exact ⟨U, Or.inr ⟨pos, X, eq, cov⟩⟩

private theorem lag_lengths (ko : Odd k) (least : p = k.minFac) (t : G)
    {U : List CycleData} (h : Decomposes k (rowBag (correctedList A B t)) U) :
    Even U.length ∧ 2 ≤ U.length ∧ U.length ≤ 2 * ((Fintype.card G + 1) / p) := by
  have len := corrected_length A B t
  have hi := h.packing.limit ko least len
  obtain ⟨_, ⟨i, parity⟩, _⟩ := h.packing.reserve ko least
  rw [h.packing.total, len, List.length_map] at parity
  rw [List.length_map] at hi
  have ne : U ≠ [] := by
    rintro rfl
    have bad := h.packing.total
    rw [len] at bad
    simp at bad
  have := List.length_pos_iff.mpr ne
  exact ⟨⟨U.length / 2, by omega⟩, by omega, hi⟩

theorem range_slack :
  ∀ (G : Type u) [Group G] [Fintype G] (k p : ℕ), LargeRange k p (Fintype.card G) →
    ∀ A B : G → ℂ, (A, B) ∈ legendrePairs k G →
      let H := Fintype.card G + 1
      let b := H / p
      let d := H % p
      let c := (p : ℤ) - 2 * b * ((b : ℤ) - 1)
      p ≤ H ∧ 2 * H < p ^ 2 ∧ 1 ≤ c ∧ Odd c ∧
      2 * (2 * (b : ℤ) - 1) * d < c * p ∧
      (∃ α ∈ roots k, ∃ L, SignedPacking k (phase α A) L) ∧
      (∃ β ∈ roots k, ∃ L, SignedPacking k (phase β B) L) ∧
      (∃ L, LagLists k A B L) ∧
      ∀ L, LagLists k A B L → ∀ t, t ≠ 1 →
        Even (L t).length ∧ 2 ≤ (L t).length ∧ (L t).length ≤ 2 * b := by
  rintro G _ _ k p ⟨hk, least, lo, size, small⟩ A B pair
  have ko := odd_of_least least (by omega)
  have pp : p.Prime := least ▸ Nat.minFac_prime hk.ne'
  have lim := list_limits ko least lo small pair
  have all (t : G) : ∃ U, t ≠ 1 → Decomposes k (rowBag (correctedList A B t)) U := by
    by_cases h : t = 1
    · exact ⟨[], fun ne => (ne h).elim⟩
    obtain ⟨U, hx⟩ := (lim.lists t h).decomposes
    exact ⟨U, fun _ => hx⟩
  choose L split using all
  have enough : p ≤ Fintype.card G + 1 := by
    have := Fintype.one_lt_card_iff_nontrivial.mp size
    obtain ⟨t, ht⟩ := exists_ne (1 : G)
    obtain ⟨_, low, high⟩ := lag_lengths ko least t (split t ht)
    have h : 1 ≤ (Fintype.card G + 1) / p := by omega
    simpa using (Nat.le_div_iff_mul_le (by omega : 0 < p)).mp h
  obtain ⟨short, slack, bound⟩ := primary_slack p _ lo enough small
  obtain ⟨a, ha, b, hb, h, l, v⟩ := signed_inputs hk least lo pair
  refine ⟨enough, short, slack, ?_, bound,
    ⟨a, ha, split_signed (list_limits ko least lo small h) pp size l⟩,
    ⟨b, hb, split_signed (list_limits ko least lo small (swap_pair h)) pp size v⟩,
    ⟨L, split⟩, fun _ hl t ht => lag_lengths ko least t (hl t ht)⟩
  obtain ⟨j, hj⟩ := ko.of_dvd_nat (least ▸ Nat.minFac_dvd k : p ∣ k)
  let b' : ℤ := ↑((Fintype.card G + 1) / p)
  refine ⟨↑j - b' * (b' - 1), ?_⟩
  change (p : ℤ) - 2 * b' * (b' - 1) = _
  have he : (p : ℤ) = 2 * j + 1 := by exact_mod_cast hj
  rw [he]
  ring

theorem range_slack_statement : RangeSlack.{u} := range_slack

end ConductorDescent
