/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Meter.SearchCost

/-!
# Radix codes for the row scan

The scan tries the entries from `E` to `-E` in decreasing order.
`parts_eq_foldl` gives this fold. `decode_extend_zero` and `decode_extend_succ`
give the coordinates when the scan extends a radix code.
-/

public section

namespace HadamardCount.Listing.Machine.Scan

open HadamardCount.Listing HadamardCount.Listing.Search HadamardCount.Listing.RowScan

/-! ## The functional row scan as a fold over values -/

/-- `down x k = [x, x - 1, …, x - k + 1]`. -/
@[expose] def down (x : ℤ) : ℕ → List ℤ
  | 0 => []
  | k + 1 => x :: down (x - 1) k

/-- The values of one coordinate, `E` first. -/
@[expose] def values (E : ℕ) : List ℤ := down E (2 * E + 1)

theorem scan_eq_foldl {σ : Type} (g : ℕ → σ → σ) (k : ℕ) (s : σ) :
    scan g k s = (List.range k).reverse.foldl (fun a i => g i a) s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp [scan, ih, List.range_succ]

private theorem down_append (x : ℤ) (a b : ℕ) :
    down x (a + b) = down x a ++ down (x - a) b := by
  induction a generalizing x with
  | zero => simp [down]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    have e : x - 1 - (a : ℤ) = x - ((a + 1 : ℕ) : ℤ) := by push_cast; ring
    simp only [down, ih, List.cons_append, e]

private theorem foldl_pos {σ : Type} (f : Part → σ → σ) (E : ℕ) (s : σ) :
    (List.range E).reverse.foldl (fun a i => f (.positive i) a) s =
      (down E E).foldl (fun a v => f (Part.ofInt v) a) s := by
  induction E generalizing s with
  | zero => rfl
  | succ E ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, ih]
    have e1 : ((E + 1 : ℕ) : ℤ) - 1 = (E : ℤ) := by push_cast; ring
    simp only [down, List.foldl_cons, e1]
    rfl

private theorem foldl_neg {σ : Type} (f : Part → σ → σ) (E : ℕ) (s : σ) :
    (List.range E).reverse.foldl (fun a i => f (.negative (E - 1 - i)) a) s =
      (down (-1) E).foldl (fun a v => f (Part.ofInt v) a) s := by
  have key : ∀ k ≤ E, ∀ s : σ,
      (List.range k).reverse.foldl (fun a i => f (.negative (E - 1 - i)) a) s =
        (down (-((E - k : ℕ) : ℤ) - 1) k).foldl (fun a v => f (Part.ofInt v) a) s := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro hk s
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.foldl_cons, ih (by omega)]
      simp only [down, List.foldl_cons]
      congr 2
      · have h : -((E - (k + 1) : ℕ) : ℤ) - 1 = Int.negSucc (E - 1 - k) := by
          rw [Int.negSucc_eq]; push_cast [Nat.sub_sub, show k + 1 ≤ E from hk]; omega
        rw [h]; rfl
      · push_cast [Nat.sub_sub, show k + 1 ≤ E from hk]; omega
  simpa using key E le_rfl s

/-- `parts E` calls its function on the values `E, E - 1, …, -E`, in this order. -/
theorem parts_eq_foldl {σ : Type} (E : ℕ) (f : Part → σ → σ) (s : σ) :
    parts E f s = (values E).foldl (fun a v => f (Part.ofInt v) a) s := by
  unfold parts
  simp only [scan_eq_foldl]
  rw [foldl_pos, foldl_neg, values, show 2 * E + 1 = (E + 1) + E by omega, down_append,
    down_append, List.foldl_append, List.foldl_append]
  simp [down, Part.ofInt]

/-- If the code is extended by a value in `[-E, E]`, coordinate `0` is that value. -/
theorem decode_extend_zero (E j w : ℕ) (v : ℤ) (h1 : -(E : ℤ) ≤ v) (h2 : v ≤ E) :
    decodeRow E (j + 1) (w * radix E + partDigit E (Part.ofInt v)) 0 = v := by
  simpa only [Part.value_ofInt] using
    decode_extend_part_zero E j w (Part.ofInt v) (Part.mag_ofInt_le E h1 h2)

/-- If the code is extended by a value in `[-E, E]`, coordinate `i + 1` of the extended
code is coordinate `i` of the code before the extension. -/
theorem decode_extend_succ (E j w : ℕ) (v : ℤ) (h1 : -(E : ℤ) ≤ v) (h2 : v ≤ E) (i : Fin j) :
    decodeRow E (j + 1) (w * radix E + partDigit E (Part.ofInt v)) i.succ =
      decodeRow E j w i :=
  decode_extend_part_succ E j w (Part.ofInt v) (Part.mag_ofInt_le E h1 h2) i

end HadamardCount.Listing.Machine.Scan
