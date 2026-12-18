module

public import ConductorDescent.NineMotion.Unequal.Availability
import ConductorDescent.NineMotion.Unequal.Counted

/-!
# Counting the available subsets

Each ten-mask contributes a single binomial coefficient.
Calling the bit counter separately at the seven possible
lengths gives exactly this sum.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

open Pentagon.Binary Finset

variable {i j b n : ℕ}

private theorem position_bound (xs : List ℕ) (i : ℕ) : tally i (positions xs) < 2 ^ 5 := by
  have ht := Capacity.tally_bound i (positions xs)
  rw [positions, List.length_map, List.length_range] at ht
  unfold positions
  omega

private theorem equal_sum (i : ℕ) (hn : n < 32) :
    OddCatalog.pop (exactly 24739 (positions (missing i)) 5 n) =
      ((range 24739).filter fun j => (free (holesAt i) (Twin.seed j)).card = n).card := by
  rw [OddCatalog.pop_count]
  apply congrArg Finset.card
  ext j
  rw [mem_filter, mem_filter, mem_range, mem_range, exactly_bit (position_bound _ _) hn]
  by_cases hj : j < 24739
  · rw [positions_count i hj, and_iff_right (hj.trans_le (by decide))]
  simp only [hj, false_and, and_false]

private theorem entry_sum (i : ℕ) (h : b+j < 32) :
    term (positions (missing i)) b j =
      ∑ k ∈ range 24739, if (free (holesAt i) (Twin.seed k)).card = b+j then
        (b+j).choose b else 0 := by
  rw [term, equal_sum i h, ← sum_filter, sum_const, smul_eq_mul]

private theorem seven (h : n ≤ b+6) :
    (∑ j ∈ range 7, if n = b+j then (b+j).choose b else 0) = n.choose b := by
  by_cases hb : b ≤ n
  · rw [sum_eq_single_of_mem (n-b) (mem_range.mpr (by omega))]
    · rw [Nat.add_sub_of_le hb, ite_eq_left rfl]
    exact fun j _ hj => ite_eq_right (by omega)
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  exact sum_eq_zero fun _ _ => ite_eq_right (by omega)

theorem count_sum (hi : i < 4914) :
    countAt i = ∑ k ∈ range 24739,
      (free (holesAt i) (Twin.seed k)).card.choose (14 - (holesAt i).card) := by
  simp only [countAt, missing_length, OddCatalog.total_sum]
  let b := 14 - (holesAt i).card
  have he (j) (hj : j ∈ range 7) : term (positions (missing i)) b j =
      ∑ k ∈ range 24739, if (free (holesAt i) (Twin.seed k)).card = b+j then
        (b+j).choose b else 0 := by
    rw [mem_range] at hj
    exact entry_sum i (by unfold b; omega)
  rw [sum_congr rfl he, sum_comm]
  exact sum_congr rfl fun _ hk => seven (free_upper hi (mem_range.mp hk))

theorem count_all :
    (∑ i ∈ range 4914, ∑ k ∈ range 24739,
      (free (holesAt i) (Twin.seed k)).card.choose (14 - (holesAt i).card)) = 836543 := by
  have he := counted
  rw [census, OddCatalog.total_sum] at he
  exact (sum_congr rfl (fun i hi => by
    rw [Nat.zero_add, count_sum (mem_range.mp hi)])).trans he

end ConductorDescent.NineMotion.Unequal
