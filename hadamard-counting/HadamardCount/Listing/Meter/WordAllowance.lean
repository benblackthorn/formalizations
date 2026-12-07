/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Meter.Instructions

/-!
# Allowances for the word instructions of the prefix test

`coordWork`, `letterWork`, `dotWork`, `coordinateChecks`, `pairChecks` and `nodeWork` are
polynomial allowances in the prefix length `p` and the sizes `m` and `n`. They bound the word
instructions of decoding one coordinate, of the alphabet test on it, of one dot product,
of the alphabet tests of all rows, of the Gram tests of all pairs of rows, and of the whole
prefix test (`prefixTest_ops`).
-/

public section

namespace HadamardCount.Listing.Instructions

/-- Word-instruction allowance for decoding one coordinate from a prefix of length `p`. -/
@[expose] def coordWork (p n : ℕ) := p+2*n+10
/-- Word-instruction allowance for testing alphabet membership on one decoded coordinate. -/
@[expose] def letterWork (p n : ℕ) := 3*coordWork p n+15
/-- Word-instruction allowance for computing one inner product of two length-`n` rows. -/
@[expose] def dotWork (p n : ℕ) := 2+n*(2*coordWork p n+4)
/-- Word-instruction allowance for testing alphabet membership across all `m × n` entries. -/
@[expose] def coordinateChecks (p m n : ℕ) := 2+m*(9+n*(letterWork p n+3))
/-- Word-instruction allowance for testing Gram inner products across all `m × m` row pairs. -/
@[expose] def pairChecks (p m n : ℕ) := 2+m*((2+m*(dotWork p n+12+3))+3)
/-- Total word-instruction allowance for evaluating `prefixTest m n D` at prefix length `p`. -/
@[expose] def nodeWork (p m n : ℕ) := 30+12*m+coordinateChecks p m n+pairChecks p m n

private theorem pow_ops {m : ℕ} (p j : ℕ) :
    (powRadix j : Expr m).ops p = 2*j+1 := by
  induction j with
  | zero => simp [powRadix,Expr.ops]
  | succ j ih => simp [powRadix, Expr.ops, ih]; omega

theorem coord_ops {m n : ℕ} (p : ℕ) (i : Fin m) (j : Fin n) :
    (coord i j).ops p ≤ coordWork p n := by
  have hj := j.isLt
  simp only [coord,Expr.ops,pow_ops,coordWork]
  omega

private theorem sum_ops_le {k : ℕ} (f : Fin k → ℕ) (b : ℕ) (h : ∀ i, f i ≤ b) :
    (∑ i, (f i + 3)) ≤ k*(b+3) := by
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (f := fun i => f i+3) (g := fun _ => b+3)
      fun i _ => Nat.add_le_add_right (h i) 3

theorem dot_ops {m : ℕ} (p n : ℕ) (i j : Fin m) : (dot n i j).ops p ≤ dotWork p n := by
  unfold dot dotWork
  simp only [Expr.ops]
  apply Nat.add_le_add_left
  simpa only [Nat.add_assoc] using sum_ops_le (fun a : Fin n =>
    (coord i a).ops p+(coord j a).ops p+1)
    (2*coordWork p n+1) (fun a => by have := coord_ops p i a; have := coord_ops p j a; omega)

theorem letter_ops {m n : ℕ} (D : Alphabet) (p : ℕ) (i : Fin m) (j : Fin n) :
    (letter D (coord i j)).ops p ≤ letterWork p n := by
  have := coord_ops p i j
  cases D <;> simp only [letter,Expr.ops,letterWork] <;> omega

private theorem all_ops {m k : ℕ} (p : ℕ) (f : Fin k → Expr m) {b : ℕ}
    (h : ∀ i, (f i).ops p ≤ b) : (Expr.all k f).ops p ≤ 2+k*(b+3) :=
  Nat.add_le_add_left (sum_ops_le _ _ h) _

private theorem row_ops (p m n : ℕ) (D : Alphabet) :
    (Expr.all m (fun i => .bin .disj (inactive i) (.all n (fun j => letter D (coord i j))))).ops
      p ≤
      coordinateChecks p m n := by
  unfold coordinateChecks
  have H := all_ops p (fun i : Fin m => Expr.bin .disj (inactive i) (.all n (fun j : Fin n =>
    letter D (coord i j))))
    (b:=6+n*(letterWork p n+3)) (fun i => by
      have h := all_ops p (fun j : Fin n => letter D (coord i j)) (letter_ops D p i)
      change 3 + _ + 1 ≤ _
      omega)
  convert H using 1; ring

private theorem pair_ops (p m n : ℕ) :
    (Expr.all m (fun i => .all m (fun j => .bin .disj (inactive i)
      (.bin .disj (inactive j) (.bin .eq (dot n i j) (.atG i j)))))).ops p ≤ pairChecks p m n :=
        by
  unfold pairChecks
  apply all_ops
  intro i
  apply all_ops
  intro j
  have := dot_ops p n i j
  change 3+(3+((dot n i j).ops p+3+1)+1)+1 ≤ _
  omega

theorem prefixTest_ops (p m n : ℕ) (D : Alphabet) : (prefixTest m n D).ops p ≤ nodeWork p m n :=
    by
  have hr := row_ops p m n D
  have hp := pair_ops p m n
  have hd := all_ops p (fun i : Fin m => Expr.bin .le (.lit 0) (.atG i i)) (b:=5) (fun _ =>
    Nat.le_refl 5)
  unfold prefixTest nodeWork
  simp only [Expr.ops] at hr hp hd ⊢
  omega

end HadamardCount.Listing.Instructions
