module

public import ConductorDescent.SmallNorm.TripleAxis
public import ConductorDescent.SmallNorm.Agreements
import ConductorDescent.SmallNorm.PrimeChanges

/-!
# Large agreement shifts form the whole group

The number of changes is subadditive under multiplication of shifts.
For seventeen sites a product of two shifts with at most twelve
changes must again have at most twelve changes, by the gap between
possible counts. A single nonidentity example generates the group.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

theorem agreements_triangle (hk : 0 < k) (row : IsRow k A) (s t : G) :
    powerCount m 1 (products s A) + powerCount m 1 (products t A) ≤
      Fintype.card G + powerCount m 1 (products (s * t) A) := by
  let f := fun t x => if A x ^ m = A (x * t) ^ m then 1 else 0
  have point (x : G) : f s x + f t (x * s) ≤ 1 + f (s * t) x := by
    simp only [f, mul_assoc]
    split_ifs <;> first | omega | grind
  have sum := sum_le_sum (s := univ) fun x _ => point x
  have move : (∑ x, f t (x * s)) = ∑ x, f t x := Equiv.sum_comp (Equiv.mulRight s) _
  rw [sum_add_distrib, sum_add_distrib, move, sum_const, card_univ, smul_eq_mul, mul_one] at sum
  simp only [power_matches hk row, card_filter]
  exact sum

private theorem score_base (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B) :
    score A B 1 = 2 + Fintype.card G + Fintype.card G := by
  rw [score, corrected_count, power_matches hk hA, power_matches hk hB]
  simp

theorem score_global (hk : 0 < k) (size : Fintype.card G = 17)
    (hA : IsRow k A) (hB : IsRow k B) (rows : SeventeenRows k A B)
    {t : G} (ne : t ≠ 1) (high : 24 ≤ score A B t) : ∀ s, s ≠ 1 → score A B s = 24 := by
  let D := univ.filter fun i => 24 ≤ score A B i
  have mem : t ∈ D := mem_filter.mpr ⟨mem_univ _, high⟩
  have closed (s) (hs : s ∈ D) : s * t ∈ D := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_cases e : s * t = 1
    · rw [e, score_base hk hA hB, size]
      decide
    have low := (mem_filter.mp hs).2
    have limit := score_choices hk size hA hB rows e
    have l := agreements_triangle (m := 7) hk hA s t
    have r := agreements_triangle (m := 7) hk hB s t
    simp only [score, corrected_count] at low high limit ⊢
    omega
  have dv := stable_card D closed
  rw [full_order (by rw [size]; decide) ne] at dv
  have all : D = univ := eq_of_subset_of_card_le (subset_univ _)
    (card_univ.trans_le (Nat.le_of_dvd (card_pos.mpr ⟨_, mem⟩) dv))
  intro s diff
  have cap : 24 ≤ score A B s :=
    (mem_filter.mp (show s ∈ D by rw [all]; exact mem_univ _)).2
  have := score_choices hk size hA hB rows diff
  omega

/-- In the absence of a large shift the row inventories have at most
162 ordered pairs agreeing in seventh power, diagonals included. -/
theorem score_small_total (hk : 0 < k) (size : Fintype.card G = 17)
    (hA : IsRow k A) (hB : IsRow k B) (rows : SeventeenRows k A B)
    (low : ∀ t, t ≠ 1 → score A B t < 24) :
    agreements 7 (rowBag A) + agreements 7 (rowBag B) ≤ 162 := by
  have cap (t) (ne : t ≠ 1) : score A B t ≤ 10 := by
    have := score_choices hk size hA hB rows ne
    have := low t ne
    omega
  have limit := agreements_limit hk hA hB 7 cap
  rw [size] at limit
  omega

theorem score_large_total (hk : 0 < k) (size : Fintype.card G = 17)
    (hA : IsRow k A) (hB : IsRow k B) (all : ∀ t, t ≠ 1 → score A B t = 24) :
    agreements 7 (rowBag A) + agreements 7 (rowBag B) = 386 := by
  classical
  have total : ∑ t, score A B t =
      2 * Fintype.card G + agreements 7 (rowBag A) + agreements 7 (rowBag B) := by
    simp only [score, corrected_count, sum_add_distrib, sum_const, card_univ, smul_eq_mul,
      agreement_total hk hA, agreement_total hk hB, Nat.mul_comm (Fintype.card G) 2]
  rw [← sum_erase_add _ _ (mem_univ 1), sum_congr rfl (fun t ht => all t (mem_erase.mp ht).1),
    sum_const, card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul, score_base hk hA hB,
    size] at total
  omega

end ConductorDescent.SmallNorm
