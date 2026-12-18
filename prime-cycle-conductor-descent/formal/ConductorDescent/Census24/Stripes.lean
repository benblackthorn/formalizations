module

public import ConductorDescent.Census24.Tokens
public import ConductorDescent.Census24.Nodes

/-!
# Parallel parent multiplicities

Each segment of the window is assigned to one parent. The side
bit selects one of its two frames. Repeating the corresponding
parent bit over a segment gives the first operand for subtraction.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

namespace Windows

open DigitCheck (mask)

open OddCatalog (rank rank_bound rank_high small small_eq)

/-- Parent nodes with the lengths of their respective segments. -/
abbrev Batch := List (ℕ × Node)

/-- Total number of rows in a batch. -/
@[expose]
def length : Batch → ℕ
  | [] => 0
  | q::ps => Nat.add q.1 (length ps)

/-- Fill each selected segment, omitting its last trim positions. -/
@[expose]
def stripe (trim : ℕ) (f : Node → Bool) : Batch → ℕ
  | [] => 0
  | q::ps => (if f q.2 then mask (q.1-trim) else 0) ||| (stripe trim f ps <<< q.1)

/-- All positions whose successor lies in the same segment. -/
@[expose]
def adjacent := stripe 1 (fun _ => true)

/-- A segment of the batch starting at a. -/
@[expose]
def Here (ps : Batch) (a w : ℕ) (p : Node) : Prop :=
  ∃ xs ys, ps = xs ++ (w,p)::ys ∧ a = length xs

/-- The frame on one side of the parent. -/
@[expose]
def frame (p : Node) (e : Bool) := columns (if e then p.2 else p.1)

/-- One bit of the parent multiplicity. -/
@[expose]
def old (ps : Batch) (b : Bank) (j d k : ℕ) : ℕ := small (fun u => tiny (fun v =>
  let t := 20*u+4*v+k
  select (side b) (stripe 0 (fun p => p.2.testBit t) ps)
    (stripe 0 (fun p => p.1.testBit t) ps)) d) j

variable {ps : Batch} {p : Node} {a w i j d k : ℕ} {b : Bank}

theorem here_of_mem (h : (w,p) ∈ ps) : ∃ a, Here ps a w p := by
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem h
  exact ⟨length xs,xs,ys,rfl,rfl⟩

theorem Here.le (h : Here ps a w p) : a+w ≤ length ps := by
  obtain ⟨xs,ys,rfl,rfl⟩ := h
  induction xs with
  | nil => simp [length]
  | cons q xs ih =>
    simp only [List.cons_append, length, Nat.add_eq]
    omega

theorem Here.stripe_bit (h : Here ps a w p) (hi : i < w) (f : Node → Bool) (t : ℕ) :
    (stripe t f ps).testBit (a+i) = (f p && decide (i < w-t)) := by
  obtain ⟨xs,ys,rfl,rfl⟩ := h
  induction xs with
  | nil =>
    simp only [List.nil_append, length, Nat.zero_add, stripe, Nat.testBit_or,
      Nat.testBit_shiftLeft, decide_eq_false (Nat.not_le.mpr hi), Bool.false_and, Bool.or_false]
    cases h : f p <;> simp [mask, Nat.testBit_two_pow_sub_one]
  | cons q xs ih =>
    simp only [List.cons_append, length, Nat.add_eq, Nat.add_assoc, stripe, Nat.testBit_or,
      Nat.testBit_shiftLeft, decide_eq_true (Nat.le_add_right _ _), Bool.true_and,
      Nat.add_sub_cancel_left, ih]
    split <;> simp [mask, Nat.testBit_two_pow_sub_one,
      show ¬q.1 + (length xs+i) < q.1-t by omega]

private theorem field_bit (x j : ℕ) (hd : d < 5) (hk : k < 3) :
    x.testBit (20*j+4*d+k) = (field (columns x j) d).testBit k := by
  change _ = (((x >>> (20*j)) &&& (2^20-1)) / 16^d % 16).testBit k
  rw [show (16 : ℕ) = 2^4 from rfl, ← pow_mul, ← Nat.shiftRight_eq_div_pow,
    Nat.testBit_mod_two_pow, decide_eq_true (show k < 4 by omega), Bool.true_and,
    Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    decide_eq_true (show 4*d+k < 20 by omega), Bool.and_true,
    Nat.testBit_shiftRight, Nat.add_assoc]

theorem Here.old_bit (h : Here ps a w p) (hi : i < w) (hd : d < 5) (hk : k < 3) :
    (old ps b j d k).testBit (a+i) =
      (field (frame p ((side b).testBit (a+i)) j) d).testBit k := by
  simp only [old, small_eq, tiny_eq, select_bit, h.stripe_bit hi, Nat.sub_zero,
    decide_eq_true hi, Bool.and_true, frame]
  cases (side b).testBit (a+i) <;> exact field_bit _ _ hd hk

end Windows

end ConductorDescent.Census24
