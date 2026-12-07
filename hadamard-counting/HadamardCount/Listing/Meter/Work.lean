/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.Traversal
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Work and peak space of the depth-first search

`work` sums a charge over every node the search visits, rejected nodes included, and
`peak` is the largest space of one branch: the stack frames of a node and its ancestors.
`work_one` counts the visited nodes: the root and the `q` children of every passing node
above the leaves. `work_le_on_tree` and `peak_le_on_tree` bound the work and the peak space
by a bound on the charge or the stack frame of one node.
-/

public section


namespace HadamardCount.Listing

/-- The sum of `charge` over every node that the search of depth `d` below `p` visits,
rejected nodes included. -/
@[expose] def work (q : ℕ) (ok : List ℕ → Bool) (charge : List ℕ → ℕ) :
    ℕ → List ℕ → ℕ
  | 0, p => charge p
  | d+1, p => if ok p then
      scan (fun i a => work q ok charge d (i :: p) + a) q (charge p)
    else charge p

/-- Summing charges over a scan adds them to its initial total. -/
theorem scan_add (f : ℕ → ℕ) (q a : ℕ) :
    scan (fun i s => f i + s) q a = (∑ i ∈ Finset.range q, f i) + a := by
  induction q generalizing a with
  | zero => simp [scan]
  | succ q ih => simp [scan, ih, Finset.sum_range_succ, Nat.add_assoc]

private theorem length_range_flatMap {α : Type} (f : ℕ → List α) (q : ℕ) :
    ((List.range q).flatMap f).length = ∑ i ∈ Finset.range q, (f i).length := by
  induction q with
  | zero => simp
  | succ q ih => simp [List.range_succ, List.flatMap_append, ih, Finset.sum_range_succ]

theorem leaves_succ_length (q : ℕ) (ok : List ℕ → Bool) (d : ℕ) (p : List ℕ) :
    (leaves q ok (d+1) p).length =
    if ok p then ∑ i ∈ Finset.range q, (leaves q ok d (i::p)).length else 0 := by
  simp only [leaves]; split
  · exact length_range_flatMap _ _
  · rfl

/-- With unit charges, the work of the search of depth `d` is one for the root plus `q` for
every passing node at a depth below `d`. -/
theorem work_one (q : ℕ) (ok : List ℕ → Bool) (d : ℕ) (p : List ℕ) :
    work q ok (fun _ => 1) d p =
      1 + q * ∑ j ∈ Finset.range d, (leaves q ok j p).length := by
  induction d generalizing p with
  | zero => simp [work]
  | succ d ih =>
    rw [Finset.sum_range_succ']
    simp only [work]
    split
    next h =>
      simp only [scan_add, ih]
      have hzero : (leaves q ok 0 p).length = 1 := by simp [leaves,h]
      simp only [leaves_succ_length,h,ite_true,hzero]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      simp [Nat.mul_add, Nat.add_comm, Nat.add_left_comm]
    next h =>
      have hn : ∀ j, (leaves q ok j p).length = 0 := by
        intro j; cases j <;> simp [leaves,h]
      simp [hn]

/-- If the charge is at most `B` at every node of length at most `m` whose digits are below
`q`, the work is at most `B` times the number of visited nodes. The hypothesis covers only
such nodes, since other digit lists can hold integers too large for a word. -/
theorem work_le_on_tree {q m : ℕ} (ok : List ℕ → Bool) (charge : List ℕ → ℕ) (B : ℕ)
    (hc : ∀ p, p.length ≤ m → (∀ i ∈ p, i < q) → charge p ≤ B)
    (d : ℕ) (p : List ℕ) (hlen : d+p.length ≤ m) (hcode : ∀ i ∈ p, i < q) :
    work q ok charge d p ≤ B * work q ok (fun _ => 1) d p := by
  induction d generalizing p with
  | zero => simpa [work] using hc p (by omega) hcode
  | succ d ih =>
    simp only [work]; split
    · simp only [scan_add, Nat.mul_add, Nat.mul_one, Finset.mul_sum]
      apply Nat.add_le_add _ (hc p (by omega) hcode)
      apply Finset.sum_le_sum
      intro i hi
      exact ih (i::p) (by simp only [List.length_cons]; omega) (by
        intro j hj; rcases List.mem_cons.mp hj with rfl | hj
        · exact Finset.mem_range.mp hi
        · exact hcode _ hj)
    · simpa using hc p (by omega) hcode

/-- The peak space of the search of depth `d` below `p`: the stack frame of `p` plus, when
`p` passes, the largest peak among its children. Only the current branch is held, not its
siblings. -/
@[expose] def peak (q : ℕ) (ok : List ℕ → Bool) (stackFrame : List ℕ → ℕ) : ℕ → List ℕ → ℕ
  | 0,p => stackFrame p
  | d+1,p =>
      stackFrame p +
        if ok p then (Finset.range q).sup (fun i => peak q ok stackFrame d (i::p)) else 0

theorem peak_le_on_tree {q m : ℕ} (ok : List ℕ → Bool) (stackFrame : List ℕ → ℕ) (B : ℕ)
    (hc : ∀ p, p.length ≤ m → (∀ i ∈ p, i < q) → stackFrame p ≤ B)
    (d : ℕ) (p : List ℕ) (hlen : d+p.length ≤ m) (hcode : ∀ i ∈ p, i < q) :
    peak q ok stackFrame d p ≤ (d+1)*B := by
  induction d generalizing p with
  | zero => simpa [peak] using hc p (by omega) hcode
  | succ d ih =>
    rw [peak, Nat.succ_mul]
    apply (Nat.add_le_add (hc p (by omega) hcode) _).trans_eq (Nat.add_comm ..)
    split
    · apply Finset.sup_le
      intro i hi
      apply ih (i::p) (by simp only [List.length_cons]; omega)
      intro j hj; rcases List.mem_cons.mp hj with rfl | hj
      · exact Finset.mem_range.mp hi
      · exact hcode _ hj
    · omega

end HadamardCount.Listing
