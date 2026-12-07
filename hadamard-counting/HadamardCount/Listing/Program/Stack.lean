/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Meter.Instructions

/-!
# Words held while an expression is evaluated

`Expr.regs_le_ops`: the number of words that evaluating an expression holds at one time,
with the left operand of each binary operation and the accumulator, index and bound of
each loop, is at most four times the number of word instructions the meter charges for it.
-/

public section


namespace HadamardCount.Listing.Instructions

private theorem bound_sup {k : ℕ} (p : ℕ) {m : ℕ} (f : Fin k → Expr m)
    (h : ∀ i, (f i).regs ≤ 4*(f i).ops p) :
    (Finset.univ.sup fun i => (f i).regs) ≤ 4*∑ i, ((f i).ops p+3) := by
  apply Finset.sup_le
  intro i _
  have hs : ((f i).ops p + 3) ≤ ∑ j, ((f j).ops p+3) :=
    Finset.single_le_sum (f := fun j => (f j).ops p+3) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  exact (h i).trans (Nat.mul_le_mul_left _ (by omega))

theorem Expr.regs_le_ops {m : ℕ} (e : Expr m) (p : ℕ) : e.regs ≤ 4*e.ops p := by
  induction e with
  | lit | len | radix | radius | atG => simp [Expr.regs,Expr.ops]
  | rowWord _ => simp [Expr.regs,Expr.ops]
  | bin op x y hx hy => simp only [Expr.regs,Expr.ops]; omega
  | sum k f h =>
    have hs := bound_sup p f h
    simp only [Expr.regs,Expr.ops]; omega
  | all k f h =>
    have hs := bound_sup p f h
    simp only [Expr.regs,Expr.ops]; omega

end HadamardCount.Listing.Instructions
