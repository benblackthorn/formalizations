module

public import ConductorDescent.SmallNorm.TernaryForms

/-!
# A small table of multiplicities

Rows are the five translates of a cubic coset. Columns specify
the fifth power of a product. The two differences within a row
are independent of the row modulo seven.

Suppose the table contains at most eight entries in total.
If some row is empty, each row consists of complete triples or
of seven identical entries. Otherwise some row is a singleton.
Its two differences determine all the rows up to complete triples.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Finset

/-- Necessary conditions on the total size and on one column. -/
@[expose]
def Balance (n k : ℕ) :=
  n = 0 ∨ (n = 3 ∨ n = 6) ∧ n = 3 * k ∨ n = 5 ∨
  n = 7 ∧ (k = 0 ∨ k = 7) ∨ n = 8 ∧ (k = 1 ∨ k = 6)

/-- Multiplicities at five fifth-root translates of three cubic phases. -/
abbrev Grid := Fin 5 → Fin 3 → ℕ

namespace Grid

/-- Number of entries in one cubic coset, counted with multiplicity. -/
@[expose]
def row (C : Grid) (i : Fin 5) := ∑ a, C i a

/-- Number of entries in all five rows, counted with multiplicity. -/
@[expose]
def total (C : Grid) := ∑ i, row C i

/-- Total count in the column with cubic exponent zero. -/
@[expose]
def first (C : Grid) := ∑ i, C i 0

/-- Differences of corresponding column counts agree across rows modulo seven. -/
@[expose]
def stable (C : Grid) :=
  ∀ i j a b, (C i a + C j b) % 7 = (C i b + C j a) % 7

variable {C : Grid} {n m k r : ℕ}

private def regular (n k : ℕ) := n = 3 * k ∨ n = 7 ∧ (k = 0 ∨ k = 7)

private theorem combine (a : regular n k) (b : regular m r) (lim : n + m ≤ 8) :
    regular (n + m) (k + r) := by unfold regular at *; omega

private theorem empty (ok : stable C) (lim : total C ≤ 8) {i : Fin 5} (h : row C i = 0) :
    Balance (total C) (first C) := by
  have nil (a : Fin 3) : C i a = 0 := Nat.eq_zero_of_le_zero
    ((single_le_sum (f := C i) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans_eq h)
  have each (j : Fin 5) : regular (row C j) (C j 0) := by
    have small : row C j ≤ 8 := (single_le_sum (f := row C)
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans lim
    have u := ok i j 0 1
    have v := ok i j 0 2
    simp only [nil, zero_add] at u v
    rw [row, Fin.sum_univ_three] at small ⊢
    unfold regular
    omega
  rw [total, Fin.sum_univ_five] at lim ⊢
  have a := combine (each 0) (each 1) (by omega)
  have b := combine a (each 2) (by omega)
  have d := combine b (each 3) (by omega)
  have e := combine d (each 4) lim
  rw [first, Fin.sum_univ_five]
  unfold regular at e
  unfold Balance
  omega

private theorem no_empty (ok : stable C) (lim : total C ≤ 8)
    (all : ∀ i, 1 ≤ row C i) : Balance (total C) (first C) := by
  have a := all 0
  have b := all 1
  have d := all 2
  have e := all 3
  have f := all 4
  have bound := lim
  rw [total, Fin.sum_univ_five] at bound
  have low (i : Fin 5) : row C i ≤ 4 := by
    fin_cases i
    all_goals norm_num
    all_goals omega
  have one : ∃ j, row C j = 1 := by
    by_contra! h
    have := h 0
    have := h 1
    have := h 2
    have := h 3
    have := h 4
    omega
  obtain ⟨j, hj⟩ := one
  have unit := hj
  rw [row, Fin.sum_univ_three] at unit
  have eq (i : Fin 5) : 3 * C i 0 + 1 = row C i + 3 * C j 0 := by
    have u := ok i j 0 1
    have v := ok i j 0 2
    have small := low i
    rw [row, Fin.sum_univ_three] at small ⊢
    rw [Nat.mod_eq_of_lt (by omega : C i 0 + C j 1 < 7),
      Nat.mod_eq_of_lt (by omega : C i 1 + C j 0 < 7)] at u
    rw [Nat.mod_eq_of_lt (by omega : C i 0 + C j 2 < 7),
      Nat.mod_eq_of_lt (by omega : C i 2 + C j 0 < 7)] at v
    omega
  have sum := sum_congr (s₁ := (univ : Finset (Fin 5))) rfl (fun i _ => eq i)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at sum
  change 3 * first C + 5 = total C + 3 * (5 * C j 0) at sum
  have min : 5 ≤ total C := by rw [total, Fin.sum_univ_five]; omega
  unfold Balance
  omega

theorem balance (ok : stable C) (lim : total C ≤ 8) :
    Balance (total C) (first C) := by
  by_cases h : ∃ i, row C i = 0
  · obtain ⟨i, e⟩ := h
    exact empty ok lim e
  exact no_empty ok lim (fun i => Nat.one_le_iff_ne_zero.mpr (fun e => h ⟨i, e⟩))

end Grid

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
