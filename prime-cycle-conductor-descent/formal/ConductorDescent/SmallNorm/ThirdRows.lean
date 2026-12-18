module

public import ConductorDescent.SmallNorm.CycleLengths
import ConductorDescent.SmallNorm.PrimeProjection
import ConductorDescent.Applications.ProjectedEnergy
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.Test
import ConductorDescent.Boundary.Splitting

/-!
# The vanishing row at least prime three

The projection estimate rules out a single full cycle without
a decomposition assumption on the corrected lists. At orders
through eleven this leaves four even and two odd inventories.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

variable {k q : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

/-- No entire row of a Legendre pair with odd alphabet can be
one full odd prime cycle. -/
theorem no_whole_cycle (ho : Odd k) (pair : (A, B) ∈ legendrePairs k G)
    (qp : q.Prime) (low : 3 ≤ q) {a : ℂ} (ha : a ∈ roots k) (eq : rowBag A = cycleBag q a) :
    False := by
  have len := congrArg Multiset.card eq
  rw [card_rowBag, card_cycleBag] at len
  have bound (t : G) (ne : t ≠ 1) :
      ‖((rowBag (correctedList A B t)).map (· ^ q)).sum‖ ≤ (q : ℝ) := by
    have row := Interval.corrected_row (P := (A, B)) pair.1 pair.2.1 t
    exact (prime_projection ho qp low (letters_rowBag _ row) (Interval.corrected_zero pair ne)
      (by rw [Interval.corrected_length, len]; omega)).bound
        (by rw [Interval.corrected_length, len]; omega)
  have constant (i : G) : A i ^ q = a ^ q := by
    apply cycle_power qp
    rw [← eq]
    exact Multiset.mem_map_of_mem A (Finset.mem_univ_val _)
  have first : ‖rowSum (fun i => A i ^ q)‖ = (q : ℝ) := by
    simp only [rowSum, constant, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_mul,
      norm_pow, Complex.norm_natCast, Complex.norm_eq_one_of_pow_eq_one ha ho.pos.ne',
      one_pow, mul_one, len]
  have energy := projected_energy ho.pos pair.1 pair.2.1 _ bound
  rw [first, len, Nat.cast_sub (by omega), Nat.cast_one] at energy
  have : (3 : ℝ) ≤ q := by exact_mod_cast low
  nlinarith [sq_nonneg ‖rowSum (fun i => B i ^ q)‖]

/-- The possible partitions on the vanishing side. -/
@[expose]
def ThirdRow (k n : ℕ) (X : Multiset ℂ) : Prop :=
  (n = 6 ∧ Two k 3 3 X) ∨
  (n = 8 ∧ Two k 3 5 X) ∨
  (n = 9 ∧ Three k 3 3 3 X) ∨
  (n = 10 ∧ (Two k 3 7 X ∨ Two k 5 5 X)) ∨
  (n = 11 ∧ Three k 3 3 5 X)

private theorem small_prime (qp : q.Prime) (low : 3 ≤ q) (high : q ≤ 8) :
    q = 3 ∨ q = 5 ∨ q = 7 := by
  have test : ∀ i : Fin 9, i.val.Prime → 3 ≤ i.val →
      i.val = 3 ∨ i.val = 5 ∨ i.val = 7 := by decide
  exact test ⟨q, by omega⟩ qp low

theorem third_row (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G ≤ 11)
    (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0) :
    ThirdRow k (Fintype.card G) (rowBag A) := by
  have len := card_rowBag A
  have pos := Fintype.card_pos (α := G)
  have first := short_zero_cycles ho least _ (letters_rowBag A pair.1) (by omega) zero
  rcases Nat.even_or_odd (rowBag A).card with even | odd
  · obtain ⟨r, s, rp, sp, lo, le, sum, form⟩ :=
      sorted_two ho least first (by omega) even (by omega)
    have := small_prime rp lo (by omega)
    have := small_prime sp (by omega) (by omega)
    rcases (show (r = 3 ∧ s = 3) ∨ (r = 3 ∧ s = 5) ∨ (r = 3 ∧ s = 7) ∨
        (r = 5 ∧ s = 5) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨by omega, form⟩
    · exact .inr (.inl ⟨by omega, form⟩)
    · exact .inr (.inr (.inr (.inl ⟨by omega, .inl form⟩)))
    exact .inr (.inr (.inr (.inl ⟨by omega, .inr form⟩)))
  have next (r : ℕ) (rp : r.Prime) (rd : r ∣ k) (ne : r ≠ 3) :
      (rowBag A).card < 3 * r := by
    have := Nat.minFac_le_of_dvd rp.two_le rd
    omega
  rcases odd_partition ho least (by decide) first odd (by omega) next with
    ⟨qp, dv, a, ha, eq⟩ | ⟨r, s, rp, sp, lo, le, sum, form⟩
  · exact (no_whole_cycle ho pair qp (least.trans_le (Nat.minFac_le_of_dvd qp.two_le dv))
      ha eq).elim
  have := small_prime rp lo (by omega)
  have := small_prime sp (by omega) (by omega)
  rcases (show (r = 3 ∧ s = 3) ∨ (r = 3 ∧ s = 5) by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr (.inr (.inl ⟨by omega, form⟩))
  exact .inr (.inr (.inr (.inr ⟨by omega, form⟩)))

end ConductorDescent.SmallNorm
