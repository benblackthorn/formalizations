module

public import ConductorDescent.SmallNorm.Deficit

/-!
# Length estimates for the deficient and ordinary columns
-/

public section

namespace ConductorDescent.SmallNorm.Comparison

open Boundary Finset

variable {r m : ℕ} {U V : Multiset ℂ} (C : Comparison r m U V)

private theorem two_le (f : Fin r → ℕ) (i j : Fin r) (ne : j ≠ i) :
    f i + f j ≤ ∑ t, f t := by
  rw [← sum_erase_add _ _ (mem_univ i), add_comm (f i)]
  exact Nat.add_le_add_right (single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨ne, mem_univ _⟩)) _

theorem left_pair (t : Fin r) (ne : t ≠ C.i) :
    (C.F C.i).card + (C.F t).card ≤ U.card := by
  rw [column_weight C.left]
  exact two_le (fun i => (C.F i).card) _ _ ne

theorem right_pair (t : Fin r) (ne : t ≠ C.i) :
    (C.H C.i).card + (C.H t).card ≤ V.card := by
  rw [column_weight C.right]
  exact two_le (fun i => (C.H i).card) _ _ ne

theorem left_le : (C.F C.i).card ≤ U.card := by
  rw [column_weight C.left]
  exact single_le_sum (f := fun i => (C.F i).card) (fun _ _ => Nat.zero_le _) (mem_univ _)

/-- Each further nonempty first column consumes a remaining entry. -/
theorem many :
    r + (C.F C.i).card ≤ (ordinary C.F).card + U.card + 1 := by
  have h (t : Fin r) : 1 + (if t = C.i then (C.F C.i).card else 0) ≤
      (if C.F t = 0 then 1 else 0) + (C.F t).card + (if t = C.i then 1 else 0) := by
    by_cases ne : t = C.i
    · subst t
      simp only [ite_true]
      omega
    rw [ite_eq_right ne, ite_eq_right ne, add_zero, add_zero]
    by_cases empty : C.F t = 0
    · simp [empty]
    rw [ite_eq_right empty, zero_add]
    exact Multiset.card_pos.mpr empty
  have total := sum_le_sum (s := univ) fun t _ => h t
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    sum_ite_eq', mem_univ, ite_true] at total
  rwa [ordinary, card_filter, column_weight C.left]

theorem few : (ordinary C.F).card + 1 ≤ r := by
  have h := card_le_univ (insert C.i (ordinary C.F))
  rwa [card_insert_of_notMem C.special, Fintype.card_fin] at h

/-- Reserve the shortest ordinary length at each ordinary position. -/
theorem mass :
    (ordinary C.F).card * (C.H C.j).card + (C.H C.i).card ≤ V.card := by
  have h := sum_le_sum (f := fun _ => (C.H C.j).card)
    (g := fun t => (C.H t).card) C.short
  rw [sum_const, smul_eq_mul] at h
  have sub := sum_le_univ_sum_of_nonneg (s := insert C.i (ordinary C.F))
    (f := fun t => (C.H t).card) (fun _ => Nat.zero_le _)
  rw [sum_insert C.special, ← column_weight C.right] at sub
  omega

/-- A second nonordinary column must fit outside this reserved mass. -/
theorem extra (t : Fin r) (ne : t ≠ C.i) (other : t ∉ ordinary C.F) :
    (ordinary C.F).card * (C.H C.j).card + (C.H C.i).card + (C.H t).card ≤ V.card := by
  have h := sum_le_sum (f := fun _ => (C.H C.j).card)
    (g := fun t => (C.H t).card) C.short
  rw [sum_const, smul_eq_mul] at h
  have sub := sum_le_univ_sum_of_nonneg (s := insert t (insert C.i (ordinary C.F)))
    (f := fun t => (C.H t).card) (fun _ => Nat.zero_le _)
  rw [sum_insert (by simp [ne, other]), sum_insert C.special, ← column_weight C.right] at sub
  omega

/-- With a first list of size at most two, every other first column is
a singleton or empty. -/
theorem left_nodup (rp : r.Prime) (cop : r.Coprime m) (size : U.card ≤ 2)
    (here : (C.F C.i).Nodup) : U.Nodup := by
  apply columns_nodup rp (root_primitive r rp.ne_zero) cop C.left C.l
  intro t
  by_cases e : t = C.i
  · rwa [e]
  have := C.left_pair t e
  have := C.positive
  exact Multiset.nodup_iff_count_le_one.mpr fun a =>
    (Multiset.count_le_card a (C.F t)).trans (by omega)

end ConductorDescent.SmallNorm.Comparison
