module

public import ConductorDescent.Interval.Small.SeptetFifteen
import ConductorDescent.Interval.Small.SeptetTripleCounts

/-!
# Three labels force three changes
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


variable {a b : ℂ}

theorem triangle_bound (hk : 0 < k) (n : Fintype.card G = 7) (row : IsRow k A)
    (ha : a ∈ roots k) (sub : cycleBag 3 a ≤ rowBag A) (ne : t ≠ 1) :
    powerCount 5 1 (products t A) ≤ 4 := by
  let S := powerImage 5 (rowBag A)
  have many : 3 ≤ S.card := by
    rw [← distinct_powers hk.ne' (by decide : Nat.Prime 5)
      (by decide : Nat.Prime 3) (by decide) _ ha]
    exact card_le_card (labels_mono 5 sub)
  have total : ∑ z ∈ S, powerCount 5 z (rowBag A) = 7 := by
    simp only [S, powerCount, powerImage, Multiset.toFinset_sum_count_eq, Multiset.card_map,
      card_rowBag, n]
  have miss (z) (h : z ∉ S) : powerCount 5 z (rowBag A) ≤ 1 := by
    have none : powerCount 5 z (rowBag A) = 0 :=
      Multiset.count_eq_zero.mpr fun hit => h (Multiset.mem_toFinset.mpr hit)
    omega
  have pos (z) (h : z ∈ S) : 0 < powerCount 5 z (rowBag A) :=
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp h)
  have low (z) (h : z ∈ S) : powerCount 5 z (rowBag A) < 7 := by
    have lt := sum_le_sum (s := S.erase z) (fun y hy => show 1 ≤ powerCount 5 y (rowBag A) from
      pos _ (mem_erase.mp hy).2)
    rw [sum_const, smul_eq_mul, card_erase_of_mem h] at lt
    rw [← sum_erase_add _ _ h] at total
    omega
  rw [decompose hk n row ne miss]
  have sum := sum_le_sum (s := S) fun z hz =>
    Nat.succ_le_of_lt (overlap_lt n ne (pos z hz) (low z hz))
  simp only [Nat.succ_eq_add_one, sum_add_distrib, sum_const, smul_eq_mul, mul_one, total] at sum
  omega

omit [Group G] in
theorem triangle_row (hk : 0 < k) (n : Fintype.card G = 7) (ha : a ∈ roots k)
    (hb : b ∈ roots k) (af : (a ^ 3) ^ 5 = 1) (bf : (b ^ 3) ^ 5 = 1)
    (eq : rowBag A = {1} + (cycleBag 3 a + cycleBag 3 b)) :
    (∀ x, (A x ^ 3) ^ 5 = 1) ∧ 13 ≤ agreements 5 (rowBag A) := by
  constructor
  · intro x
    have mem : A x ∈ rowBag A := Multiset.mem_map_of_mem _ (mem_univ_val _)
    rw [eq] at mem
    simp only [Multiset.mem_add, Multiset.mem_singleton] at mem
    rcases mem with w|w|w
    · rw [w, one_pow, one_pow]
    · rwa [cycle_power (by decide) w]
    rwa [cycle_power (by decide) w]
  have c := agreements_one_label 5 1 A
  have three : powerCount 5 1 (rowBag A) = 3 := by
    rw [eq, powerCount_add, powerCount_add, uniform_block hk (by decide) (by decide) ha
      (by rw [pow_right_comm]; exact af) (one_pow _),
      uniform_block hk (by decide) (by decide) hb (by rw [pow_right_comm]; exact bf) (one_pow _)]
    simp [powerCount]
  rw [three,n] at c
  exact c

end ConductorDescent.Interval.Small.Septet
