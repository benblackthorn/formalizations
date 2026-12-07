/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.SingleScale.AnchorCodes
import Mathlib.Data.Finset.Dedup
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The sparse table of large entries

For a square integer matrix `X` with squared Frobenius norm at most `n²`, the sparse
table `sparseTable h X` lists the position and value of each entry of absolute value above
`h`; there are at most `n² / (h + 1)²` such entries (`support_card`). An entry is
read back from the table if the table has it, and otherwise from its letter in
`[-h, h]` (`recover`). All anchors share one table. Each place of the table has
`sparseTablePlaceChoices n` possible contents.
-/

public section

namespace HadamardCount.SingleScale
open scoped BigOperators

/-- The positions of an `n × n` matrix. -/
abbrev Pos (n : ℕ) := Fin n × Fin n
/-- Letters for the integers in `[-h, h]`. -/
abbrev Letter (h : ℕ) := Fin (2*h+1)
/-- Tables with `m` places, each empty or holding a position and a value in `[-n, n]`. -/
abbrev SparseTable (n m : ℕ) := Fin m → Option (Pos n × Letter n)

/-- The number `n² (2n + 1) + 1` of possible contents of one place of the sparse table: it is
empty, or holds a position of an `n × n` matrix and a value in `[-n, n]`. -/
@[expose]
def sparseTablePlaceChoices (n : ℕ) : ℕ := n*n*(2*n+1)+1

/-- The letter of `z` for `|z| ≤ B`, and the letter of `-B` otherwise. -/
@[expose]
def put (B : ℕ) (z : ℤ) : Letter B :=
  if hz : z.natAbs ≤ B then
    ⟨(z+B).toNat, by have h := Int.le_natAbs (a := z); omega⟩
  else ⟨0,by omega⟩

/-- The integer in `[-B, B]` of a letter. -/
@[expose]
def get (B : ℕ) (v : Letter B) : ℤ := (v.val : ℤ)-B

theorem get_put {B : ℕ} {z : ℤ} (h : z.natAbs ≤ B) : get B (put B z) = z := by
  simp only [get,put,dite_eq_left h]
  have hl : -z ≤ (z.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -z))
  omega

/-- The positions of the entries of `X` of absolute value above `h`. -/
@[expose]
noncomputable def support {n : ℕ} (h : ℕ) (X : ZMat n n) : Finset (Pos n) :=
  Finset.univ.filter (fun p => h < (X p.1 p.2).natAbs)

theorem normSq_entries {n : ℕ} (X : ZMat n n) :
    (∑ p : Pos n, (X p.1 p.2).natAbs^2) = natNormSq X := by
  simp [natNormSq,Fintype.sum_prod_type]

theorem entry_abs_le {n : ℕ} {X : ZMat n n} (h : natNormSq X ≤ n^2) (p : Pos n) :
    (X p.1 p.2).natAbs ≤ n := by
  have he := Finset.single_le_sum (s := (Finset.univ : Finset (Pos n)))
    (f := fun q => (X q.1 q.2).natAbs^2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  rw [normSq_entries] at he
  nlinarith

/-- If `X` has squared Frobenius norm at most `n²`, at most `n² / (h + 1)²` entries of `X`
have absolute value above `h`. -/
theorem support_card {n h : ℕ} {X : ZMat n n} (hx : natNormSq X ≤ n^2) :
    (support h X).card ≤ n^2/(h+1)^2 := by
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  calc
    (support h X).card*(h+1)^2 = ∑ _p ∈ support h X, (h+1)^2 := by simp
    _ ≤ ∑ p ∈ support h X, (X p.1 p.2).natAbs^2 := by
      apply Finset.sum_le_sum; intro p hp
      exact Nat.pow_le_pow_left (Finset.mem_filter.mp hp).2 2
    _ ≤ ∑ p : Pos n, (X p.1 p.2).natAbs^2 :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ n^2 := (normSq_entries X).le.trans hx

/-- The positions of the entries with absolute value above `h`, paired with their letters
under `put n`. The letters recover the entry values when `natNormSq X ≤ n^2`. -/
@[expose]
noncomputable def entries {n : ℕ} (h : ℕ) (X : ZMat n n) : List (Pos n × Letter n) :=
  (support h X).toList.map (fun p => (p,put n (X p.1 p.2)))

/-- The first `n² / (h + 1)²` places of `entries h X`, with empty places after the list ends.
If `natNormSq X ≤ n^2`, the table records every entry with absolute value above `h`. -/
@[expose]
noncomputable def sparseTable {n : ℕ} (h : ℕ) (X : ZMat n n) : SparseTable n (n^2/(h+1)^2) :=
  fun k => (entries h X)[k.val]?

private theorem mem_entries {n h : ℕ} {X : ZMat n n} {p : Pos n} {v : Letter n} :
    (p,v) ∈ entries h X ↔ h < (X p.1 p.2).natAbs ∧ put n (X p.1 p.2) = v := by
  classical
  rcases p with ⟨i,j⟩
  simp [entries,support]

private theorem mem_sparseTable {n h : ℕ} {X : ZMat n n} (hx : natNormSq X ≤ n^2)
    (p : Pos n) (v : Letter n) :
    (∃ k, sparseTable h X k = some (p,v)) ↔ h < (X p.1 p.2).natAbs ∧ put n (X p.1 p.2) = v := by
  rw [← mem_entries]
  constructor
  · rintro ⟨k,hk⟩; exact List.mem_of_getElem? hk
  · intro hp
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hp
    have hl : k < (entries h X).length := (List.getElem?_eq_some_iff.mp hk).choose
    have hlen : (entries h X).length = (support h X).card := by simp [entries]
    exact ⟨⟨k,hl.trans_le (hlen ▸ support_card hx)⟩,hk⟩

/-- The value that the table records at position `p`, if any. -/
@[expose]
noncomputable def peek {n m : ℕ} (T : SparseTable n m) (p : Pos n) : Option (Letter n) :=
  if h : ∃ v, ∃ k, T k = some (p,v) then some (Classical.choose h) else none

/-- The entry at position `p`: the value in the table if the table has one, and the integer
of the letter `v` otherwise. -/
@[expose]
noncomputable def read {n m : ℕ} (h : ℕ) (T : SparseTable n m) (p : Pos n) (v : Letter h) : ℤ :=
  match peek T p with | none => get h v | some a => get n a

/-- If `X` has squared Frobenius norm at most `n²`, the sparse table of `X` and the letter of
an entry give the entry back. -/
theorem recover {n h : ℕ} {X : ZMat n n} (hx : natNormSq X ≤ n^2) (p : Pos n) :
    read h (sparseTable h X) p (put h (X p.1 p.2)) = X p.1 p.2 := by
  classical
  by_cases hp : ∃ v, ∃ k, sparseTable h X k = some (p,v)
  · have hv := ((mem_sparseTable hx p (Classical.choose hp)).mp (Classical.choose_spec hp)).2
    simp only [read,peek,dite_eq_left hp,← hv]
    exact get_put (entry_abs_le hx p)
  · simp only [read,peek,dite_eq_right hp]
    apply get_put
    by_contra! hnot
    exact hp ⟨_,(mem_sparseTable hx p _).mpr ⟨hnot,rfl⟩⟩

end HadamardCount.SingleScale
