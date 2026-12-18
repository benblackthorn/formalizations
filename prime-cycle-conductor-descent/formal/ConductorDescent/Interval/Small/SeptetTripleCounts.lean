module

public import ConductorDescent.Interval.Small.SeptetThreeSet

/-!
# Agreements from the repeated labels
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


variable {d : ℕ}

theorem decompose (hk : 0 < k) (n : Fintype.card G = 7) (row : IsRow k A)
    (ne : t ≠ 1) {S : Finset ℂ} (few : ∀ z ∉ S, powerCount m z (rowBag A) ≤ 1) :
    powerCount m 1 (products t A) = ∑ z ∈ S, overlap m A z t := by
  simp only [power_matches hk row, card_filter, overlap]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases yes : A x ^ m = A (x * t) ^ m
  · have hit : A x ^ m ∈ S := by
      by_contra miss
      have small := few _ miss
      have pos : 0 < powerCount m (A x ^ m) (rowBag A) :=
        Multiset.count_pos.mpr
          (Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ (mem_univ_val _)))
      have none := overlap_lt n ne pos (by omega)
      have lower : 0 < overlap m A (A x ^ m) t :=
        sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, mem_univ _, by simp [yes]⟩
      omega
    simp [← yes, hit]
  have miss (z : ℂ) : ¬ (A x ^ m = z ∧ A (x * t) ^ m = z) := fun h =>
    yes (h.1.trans h.2.symm)
  simp [yes, miss]

theorem Triples.limits (hk : 0 < k) (n : Fintype.card G = 7) (row : IsRow k A)
    (h : Triples m d A) (ne : t ≠ 1) :
    let u := powerCount m 1 (products t A)
    let v := powerCount m 1 (products (t ^ 2) A)
    u ≤ 2 * d ∧ u + v ≤ 3 * d ∧ 2 * u ≤ 3 * d + v ∧ 2 * d ≤ 2 * u + v := by
  obtain ⟨S, size, full, few⟩ := h
  dsimp only
  rw [decompose hk n row ne few, decompose hk n row (double_ne n ne) few]
  have f := sum_le_sum (s := S) (fun z hz => show overlap m A z t ≤ 2 from
    Nat.le_of_lt_succ <| (overlap_lt (A := A) (z := z) (m := m) n ne
      (by rw [full z hz]; decide) (by rw [full z hz]; decide)).trans_eq (full z hz))
  have s := sum_le_sum (s := S) fun z hz => at_most_three n ne (full z hz)
  have l := sum_le_sum (s := S) fun z hz => (doubled n (full z hz) t).1
  have r := sum_le_sum (s := S) fun z hz => (doubled n (full z hz) t).2
  simp only [sum_const, size, smul_eq_mul, sum_add_distrib, ← mul_sum] at f s l r
  omega

end ConductorDescent.Interval.Small.Septet
