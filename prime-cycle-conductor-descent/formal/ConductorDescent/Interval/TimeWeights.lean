module

public import ConductorDescent.Interval.TimePacking

/-!
# What length fifty-six permits

With least prime seven, a departure from uniform sevens needs
two distinct outside primes. If thirteen occurs and the only other
length outside seven is at most nineteen, that length is eleven
with multiplicity two or seventeen with multiplicity one.
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

variable {k q r : ℕ} {X : Multiset ℂ} {L : List ℕ}

theorem prime_low (least : 7 = k.minFac) (qp : q.Prime) (dv : q ∣ k) (ne : q ≠ 7) :
    11 ≤ q := by
  have low := Nat.minFac_le_of_dvd qp.two_le dv
  by_contra! small
  have test : ∀ i : Fin 11, 7 ≤ i.val → i.val.Prime → i.val = 7 := by decide
  exact ne (test ⟨q, small⟩ (by dsimp; omega) qp)

private theorem single_sum (q : ℕ) (rule : ∀ r ∈ L, r = 7 ∨ r = q) :
    ∃ i, L.sum = 7 * i + q * L.count q := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a L ih =>
    obtain ⟨i, hi⟩ := ih (fun r hr => rule r (List.mem_cons_of_mem _ hr))
    rw [List.sum_cons, List.count_cons, hi]
    by_cases e : a = q
    · exact ⟨i, by simp only [e, beq_self_eq_true, ite_true, Nat.mul_add, Nat.mul_one]; omega⟩
    obtain rfl := (rule a (by simp)).resolve_right e
    exact ⟨i + 1, by rw [ite_eq_right (by simpa only [beq_iff_eq]), add_zero]; omega⟩

theorem Packing.another (h : Packing k X L) (least : 7 = k.minFac) (size : L.sum = 56)
    (mem : q ∈ L) (ne : q ≠ 7) : ∃ r ∈ L, r ≠ 7 ∧ r ≠ q := by
  by_contra! sole
  obtain ⟨qp, dv, _⟩ := h.part mem
  obtain ⟨i, hi⟩ := single_sum q (L := L)
    (fun r hr => or_iff_not_imp_left.mpr (sole r hr))
  have whole : 7 ∣ 7 * i + q * L.count q := by rw [← hi, size]; decide
  have mult : 7 ∣ q * L.count q := (Nat.dvd_add_iff_right (dvd_mul_right 7 i)).mpr whole
  have cop := (Nat.coprime_primes (by decide : Nat.Prime 7) qp).mpr ne.symm
  have many := Nat.le_of_dvd (List.count_pos_iff.mpr mem) (cop.dvd_of_dvd_mul_left mult)
  have large := Nat.mul_le_mul (prime_low least qp dv ne) many
  omega

private theorem mass (q : ℕ) (ne : q ≠ 13) (rule : ∀ r ∈ L, r = 7 ∨ r = 13 ∨ r = q) :
    ∃ i, L.sum = 7 * i + 13 * L.count 13 + q * L.count q := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a L ih =>
    obtain ⟨i, hi⟩ := ih (fun r hr => rule r (List.mem_cons_of_mem _ hr))
    rw [List.sum_cons, List.count_cons, List.count_cons, hi, Nat.mul_add q, Nat.mul_add 13]
    by_cases e : a = q
    · exact ⟨i, by simp only [e, beq_iff_eq, ne, ite_false, ite_true, mul_zero, mul_one]; omega⟩
    simp only [beq_iff_eq, e, ite_false, mul_zero]
    rcases (rule a (by simp)).imp_right (fun h => h.resolve_right e) with rfl | rfl
    · exact ⟨i + 1, by norm_num; omega⟩
    · exact ⟨i, by norm_num; omega⟩

theorem weights (qp : q.Prime) (lo : 11 ≤ q) (hi : q ≤ 19) (ne : q ≠ 13)
    (size : L.sum = 56) (mem : 13 ∈ L) (rule : ∀ r ∈ L, r = 7 ∨ r = 13 ∨ r = q) :
    (q = 11 ∧ L.count q = 2 ∧ L.count 13 = 1) ∨
      (q = 17 ∧ L.count q = 1 ∧ L.count 13 = 3) := by
  have opts : q = 11 ∨ q = 17 ∨ q = 19 := by
    have test : ∀ i : Fin 20, 11 ≤ i.val → i.val.Prime → i.val ≠ 13 →
        i.val = 11 ∨ i.val = 17 ∨ i.val = 19 := by decide
    exact test ⟨q, by omega⟩ lo qp ne
  obtain ⟨i, eq⟩ := mass q ne rule
  have pos := List.count_pos_iff.mpr mem
  have low : 11 * L.count q ≤ q * L.count q := Nat.mul_le_mul_right _ lo
  rcases show L.count q = 0 ∨ L.count q = 1 ∨ L.count q = 2 ∨ L.count q = 3 by omega
    with h | h | h | h <;> rw [h] at eq <;> rw [h] <;> omega

end ConductorDescent.Interval.Time
