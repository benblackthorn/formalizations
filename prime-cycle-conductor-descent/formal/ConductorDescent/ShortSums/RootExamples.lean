module

public import ConductorDescent.Boundary.Roots
public import ConductorDescent.ShortSums.Rows
import ConductorDescent.Boundary.Splitting
import ConductorDescent.ShortSums.Trace
import ConductorDescent.ShortSums.Ranges
import ConductorDescent.Support.Products
import ConductorDescent.Interval.Realization
import ConductorDescent.Interval.ListCycles
import Mathlib.Tactic.NormNum.Prime

/-!
# A sharp shortage at eight terms

All products of a nonidentity cube root and a nonidentity fifth root
give the sum one, without using one. A separate example over the cube
roots checks the removal of a 1 from a row of sum 1.
-/

public section

namespace ConductorDescent.Examples

open Boundary ConductorDescent.Interval

private theorem least_fifteen : 3 = Nat.minFac 15 := by norm_num

/-- Both bounds for a letter of exact order fifteen. -/
theorem trace_at_fifteen :
    -1 / 2 ≤ (normalizedTrace 15 (root 15)).re ∧
    (normalizedTrace 15 (root 15)).re ≤ 1 / (2 * 4) := by
  have prim := root_primitive 15 (by decide)
  have z := (trace_bounds 15 3 (by decide) (by decide) least_fifteen
    (root 15) prim.pow_eq_one).2 (prim.ne_one (by decide))
  have next : NextFactor 15 3 5 := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro r hr _ h
    by_contra! bad
    obtain rfl : r = 4 := by omega
    exact (by decide : ¬Nat.Prime 4) hr
  have lo := z.1
  have hi := z.2.1 5 next
  norm_num at lo hi ⊢
  exact ⟨lo, hi⟩

/-- Equality in the two-prime shortage bound. -/
theorem missing_at_eight :
    ∃ Y : Multiset ℂ, (∀ z ∈ Y, z ∈ roots 15) ∧ Y.sum = 1 ∧ 1 ∉ Y ∧
      Y.card = 8 ∧ ∃ q, NextFactor 15 3 q ∧ (3 - 1) * (q - 1) ≤ Y.card := by
  obtain ⟨T, _, mem, ne, value, card, _⟩ := sharp_shortage
  let Y := T.val
  have letters : ∀ z ∈ Y, z ∈ roots 15 := mem
  have miss : (1 : ℂ) ∉ Y := ne
  have product_sum : Y.sum = 1 := by
    simpa only [Finset.sum_eq_multiset_sum, Multiset.map_id'] using value
  refine ⟨Y, letters, product_sum, miss, card, ?_⟩
  have h : ¬ ({1} : Multiset ℂ) ≤ Y := by simpa using miss
  simpa only [Multiset.card_singleton] using missing_letter 15 3 (by decide) (by decide)
    least_fifteen _ Y (by simp [roots]) letters
    (by rw [Multiset.sum_singleton]; exact product_sum.symm)
    (by simp) h

private theorem cube_letters : AllLetters 3 (cycleBag 3 1) := by
  intro z hz
  exact (cycle_power (by decide : Nat.Prime 3) hz).trans (one_pow _)

private theorem three_only (q : ℕ) (pr : q.Prime) (dv : q ∣ 3) : q = 3 :=
  (Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp dv

private theorem LL_three : LamLeung 3 3 := by
  intro X letters zero _
  have cyc := cycles_of_two_primes (p := 3) (q := 3) (by decide : 0 < 3)
    (fun q pr dv => Or.inl (three_only q pr dv)) letters zero
  obtain ⟨h, _, c, hc, eq⟩ := uniform_decomposition three_only cyc
  exact ⟨h, fun _ => 3, c, fun _ => root 3,
    fun i => ⟨Nat.prime_three, dvd_rfl, hc i, root_primitive _ (by decide)⟩, eq⟩

/-- The three cube roots meet the splitting hypotheses without an outside premise. -/
theorem split_at_three : PrimePartition 3 (cycleBag 3 1) :=
  (splitting_ranges 3 3 (by decide) (by decide) Nat.prime_three.minFac_eq.symm LL_three).2 _
    cube_letters (cycle_sum Nat.prime_three _) (.inl (by simp))

/-- The additional copy of one can be removed, even though there is no second prime. -/
theorem positive_at_four :
    ∃ Y : Multiset ℂ, 1 ::ₘ cycleBag 3 1 = 1 ::ₘ Y ∧ Y.sum = 0 ∧ Y.card = 3 := by
  have letters : AllLetters 3 (1 ::ₘ cycleBag 3 1) := by
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | h
    · exact one_pow _
    · exact cube_letters _ h
  have small : ∀ q, NextFactor 3 3 q → (1 ::ₘ cycleBag 3 1).card < (3 - 1) * (q - 1) := by
    intro q h
    exact False.elim (h.2.2.1.ne (three_only _ h.1 h.2.1).symm)
  simpa only [Multiset.card_cons, card_cycleBag, Nat.add_sub_cancel] using
    (signed_lengths 3 3 (by decide) (by decide) Nat.prime_three.minFac_eq.symm
      _ letters (by simp)).2
      (by rw [Multiset.sum_cons, cycle_sum Nat.prime_three, add_zero]) small

end ConductorDescent.Examples
