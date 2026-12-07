/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.FunctionalRowScan

/-!
# The row scan lists the rows of a given squared norm

`visit` chooses the entries of a row one at a time from `parts`, keeps the remaining
squared norm, and recurses only when the square of the entry is at most what remains.
`row_eq_filtered` shows that, for every output function, `row` outputs the same rows in the
same order as the scan `rowScan` of all radix codes filtered by `rowNormSq v = target`, so
pruning removes only rows of another squared norm. If the extension uses an entry in
`[-E, E]`, `rowNormSq_extend` adds its square to the squared norm of the code.
-/

public section


namespace HadamardCount.Listing.Search
open RowScan

private def unpruned {σ : Type} (E : ℕ) (emit : ℕ → σ → σ) : ℕ → ℕ →
    ℤ → σ → σ
  | 0,w,r,s => if r=0 then emit w s else s
  | k+1,w,r,s => parts E (fun p x => unpruned E emit k
      (w*radix E+partDigit E p) (r-p.value^2) x) s

/-- Pruned recursive row scan extending radix code `w` by `k` entries whose squares sum to the
remaining target `r`. -/
@[expose] def visit {σ : Type} (E : ℕ) (emit : ℕ → σ → σ) : ℕ → ℕ → ℤ → σ → σ
  | 0,w,r,s => if r=0 then emit w s else s
  | k+1,w,r,s => if r<0 then s else
      parts E (fun p x => if p.value^2≤r then visit E emit k
        (w*radix E+partDigit E p) (r-p.value^2) x else x) s

private theorem scan_id {σ : Type} (n : ℕ) (s : σ) : scan (fun _ x => x) n s = s := by
  induction n with | zero => rfl | succ n ih => exact ih

private theorem parts_id {σ : Type} (E : ℕ) (s : σ) : parts E (fun _ x => x) s=s :=
  (parts_digit_eq E (fun _ x => x) s).trans (scan_id _ _)

private theorem unpruned_neg {σ : Type} (E : ℕ) (emit : ℕ → σ → σ) (k w : ℕ) (r : ℤ)
    (hr : r<0) (s : σ) : unpruned E emit k w r s=s := by
  induction k generalizing w r s with
  | zero => simp [unpruned,hr.ne]
  | succ k ih =>
    unfold unpruned
    apply Eq.trans (parts_congr_valid E _ (fun _ x => x) _ s) (parts_id E s)
    intro p _ x; exact ih _ _ (by linarith [sq_nonneg p.value]) x

private theorem visit_eq {σ : Type} (E : ℕ) (emit : ℕ → σ → σ) (k w : ℕ) (r :
    ℤ) (s : σ) :
    visit E emit k w r s = unpruned E emit k w r s := by
  induction k generalizing w r s with
  | zero => rfl
  | succ k ih =>
    by_cases h : r<0
    · simp only [visit,h,ite_true]; exact (unpruned_neg E emit (k+1) w r h s).symm
    · simp only [visit,h,ite_false,unpruned]
      apply parts_congr_valid
      intro p _ x
      by_cases hp : p.value^2≤r
      · simp only [hp,ite_true]; exact ih _ _ _
      · simp only [hp,ite_false]; exact (unpruned_neg E emit k _ _ (by omega) x).symm

/-- Sum of squares of the `d` entries decoded from base-`radix E` row code `w`. -/
@[expose] def rowNormSq (E d w : ℕ) : ℤ := ∑ j, (decodeRow E d w j)^2

theorem rowNormSq_extend (E d w : ℕ) (p : Part) (h : p.mag≤E) :
    rowNormSq E (d+1) (w*radix E+partDigit E p)=p.value^2+rowNormSq E d w := by
  rw [rowNormSq, Fin.sum_univ_succ, decode_extend_part_zero E d w p h]
  simp_rw [decode_extend_part_succ E d w p h]
  rfl

private theorem unpruned_spec {σ : Type} (E : ℕ) (emit : ℕ → σ → σ)
    (k d w : ℕ) (r : ℤ) (s : σ) :
    unpruned E emit k w r s =
      descend E
        (fun v x => if rowNormSq E (d+k) v = r + rowNormSq E d w then emit v x else x)
        k w s := by
  induction k generalizing d w r s with
  | zero =>
    have h : (rowNormSq E d w = r+rowNormSq E d w) ↔ r=0 := by omega
    simp [unpruned,descend,h]
  | succ k ih =>
    simp only [unpruned,descend]
    apply parts_congr_valid
    intro p hp x
    rw [ih (d+1)]
    have hn : d+1+k=d+(k+1) := by omega
    have hr : (r-p.value^2)+rowNormSq E (d+1) (w*radix E+partDigit E p)=r+rowNormSq E d w := by
      rw [rowNormSq_extend E d w p hp]; ring
    rw [hn,hr]

/-- Enumerate all length-`n` radix codes with entries in `[-E, E]` and squared norm `target`,
passing each to `emit`. -/
@[expose] def row {σ : Type} (E n : ℕ) (target : ℤ) (emit : ℕ → σ → σ) (s : σ) : σ :=
  visit E emit n 0 target s

theorem row_eq_filtered {σ : Type} (E n : ℕ) (target : ℤ) (emit : ℕ → σ → σ) (s : σ) :
    row E n target emit s = rowScan E n (fun v x =>
      if rowNormSq E n v=target then emit v x else x) s := by
  unfold row
  rw [visit_eq]
  have he : rowNormSq E 0 0=0 := by simp [rowNormSq]
  simpa only [he,Int.add_zero,Nat.zero_add,rowScan] using (unpruned_spec E emit n 0 0 target s)

end HadamardCount.Listing.Search
