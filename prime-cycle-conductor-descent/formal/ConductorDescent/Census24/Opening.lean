module

public import ConductorDescent.Census24.Thirds

/-!
# Splitting the content into thirds

The first two columns determine the third by subtraction.
The count of digit one in the first column fixes the allowed
range for that digit in the second.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- All individual columns of height eight under the content bound. -/
@[expose]
def thirdsPool : List ℕ := (columnsOf 8).filter (fits content)

/-- The maximal count among three counts summing to five is at least two. -/
@[expose]
def firsts : List ℕ := thirdsPool.filter fun x => Nat.ble 2 (field x 1)

/-- The orientation restriction with u copies of digit one first. -/
@[expose]
def orientedPool (u : ℕ) : List ℕ :=
  thirdsPool.filter fun y =>
    let v := field y 1
    Nat.ble v u && Nat.blt 5 (Nat.add (Nat.add u u) v)

/-- Select the appropriate pool before checking the other counts. -/
@[expose]
def pool (u : ℕ) : List ℕ :=
  match u with
  | 2 => orientedPool 2
  | 3 => orientedPool 3
  | 4 => orientedPool 4
  | 5 => orientedPool 5
  | _ => orientedPool u

/-- Second columns compatible with first column x. -/
@[expose]
def seconds (x : ℕ) : List ℕ :=
  (pool (field x 1)).filter (fits (Nat.sub content x))

private theorem pool_eq (u : ℕ) : pool u = orientedPool u := by
  unfold pool
  split <;> rfl

variable {w : Word}

private theorem fits_one (hb : Balanced w) (j : ℕ) (hj : j < 3) :
    column 3 w j ∈ thirdsPool := by
  refine List.mem_filter.mpr ⟨actual_column (Or.inl (Or.inl rfl)) hj w,?_⟩
  let rest := fun d : ℕ => count w d - bin 3 w j d
  have le (d : ℕ) : rest d ≤ 5 := (Nat.sub_le _ _).trans
    ((Nat.le_add_right _ _).trans (hb d).le)
  have he : column 3 w j + pack rest = content := by
    rw [column, ← pack_add, ← pack_content hb]
    apply pack_congr
    intro d _
    have ht : bin 3 w j d ≤ count w d :=
      card_le_card fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2⟩
    exact Nat.add_sub_of_le ht
  rw [← he]
  exact fits_add (le 0) (le 1) (le 2) (le 3) (le 4) _

theorem opening (hb : Balanced w) (ho : Initial w) :
    column 3 w 0 ∈ firsts ∧ column 3 w 1 ∈ seconds (column 3 w 0) := by
  have he := three_columns hb
  have hs := five_ones hb
  have hf (j : ℕ) : field (column 3 w j) 1 = bin 3 w j 1 := by
    simpa using field_column hb 3 j (by decide : 1 < 5)
  unfold Initial at ho
  simp only [firsts, seconds, pool_eq, orientedPool, List.mem_filter, Bool.and_eq_true,
    Nat.ble_eq, Nat.blt_eq, Nat.add_eq, Nat.sub_eq, hf]
  refine ⟨⟨fits_one hb _ (by decide),by omega⟩,⟨fits_one hb _ (by decide),by omega⟩,?_⟩
  rw [show content - column 3 w 0 = column 3 w 1 + column 3 w 2 by omega]
  exact fits_column hb _ _ _

end ConductorDescent.Census24
