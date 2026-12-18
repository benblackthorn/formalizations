module

public import ConductorDescent.Census24.HalfCodes
public import ConductorDescent.Census24.Addresses

/-!
# The tests on a window

For every parent the positions in its segment serve both halves.
Thus the length test counts twice the number of rows. The order
tests compare neighbours only within their own segment.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Bits → Frame

namespace Windows

open DigitCheck (mask)

/-- Unoriented choices for each column, including both orders. -/
@[expose]
def choices (r : ℕ) (a : Frame) (j : ℕ) : List ℕ := options (24/(2*r)) (a j) false

/-- Number of addresses for one side. -/
@[expose]
def arity (r : ℕ) (a : Frame) := extent (choices r a) 0 r

/-- Check the sum of the two address counts for each parent. -/
@[expose]
def sizes (r : ℕ) (q : ℕ × Node) :=
  Nat.beq (Nat.mul q.1 2)
    (Nat.add (arity r (frame q.2 true)) (arity r (frame q.2 false)))

/-- Rows whose low half is strictly smaller than their high half. -/
@[expose]
def oriented (ps : Batch) (b : Bank) (r : ℕ) :=
  above (half ps b r true) (half ps b r false) (10*r)

/-- All row tests for the given batch. -/
@[expose]
def check (ps : Batch) (b : Bank) (r : ℕ) : Bool :=
  Nat.ble (length ps) (capacity r) && ps.all (sizes r) &&
    contains (flip r (bad ps b r) &&& oriented ps b r) (mask (length ps)) &&
    contains (ordered r (half ps b r false) (tag ps b r) (10*r) (size r) (side b)) (adjacent ps)

/-- The order relation on two rows of the bank. -/
abbrev Earlier (ps : Batch) (b : Bank) (r i j : ℕ) :=
  Before (half ps b r false) (tag ps b r) (10*r) (size r) (side b) i j

/-- Verified segment for a parent with regular frames. -/
structure Segment (ps : Batch) (p : Node) (b : Bank) (r a w : ℕ) : Prop where
  count : w*2 = arity r (frame p true) + arity r (frame p false)
  room : a+w ≤ capacity r
  rows : ∀ i < w, Written ps p b r (a+i)
  smaller : ∀ i < w, code ps b r (a+i) false < code ps b r (a+i) true
  follows : ∀ i, i+1 < w → Earlier ps b r (a+i) (a+(i+1))

variable {ps : Batch} {p : Node} {b : Bank} {r i j a w : ℕ}

theorem segment_of_check (hr : Late r) (hc : check ps b r = true) (h : Here ps a w p)
    (hp : ∀ e, Regular r (frame p e)) : Segment ps p b r a w := by
  simp only [check, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨hcap,hlen⟩,hrows⟩,hord⟩ := hc
  have ha := h.le.trans hcap
  have valid (i : ℕ) (hi : i < w) : (bad ps b r).testBit (a+i) = false ∧
      code ps b r (a+i) false < code ps b r (a+i) true := by
    have ht := contains_bit hrows (i := a+i) (by
      rw [mask, Nat.testBit_two_pow_sub_one, decide_eq_true (by have := h.le; omega)])
    rw [Nat.testBit_and, Bool.and_eq_true, flip_bit (by omega : a+i < capacity r),
      Bool.not_eq_true', oriented, above_bit] at ht
    exact ht
  refine ⟨?_,ha,fun i hi => written hr h hi (by omega) (hp _) (valid i hi).1,
    fun i hi => (valid i hi).2,?_⟩
  · have he : (w,p) ∈ ps := by
      obtain ⟨xs,ys,rfl,_⟩ := h
      simp
    exact Nat.beq_eq.mp (hlen _ he)
  intro i hi
  rw [← Nat.add_assoc]
  apply ordered_bit (r := r) (by omega)
  apply contains_bit hord
  rw [adjacent, h.stripe_bit (by omega : i < w), decide_eq_true (by omega)]
  rfl

theorem Segment.before (h : Segment ps p b r a w) (hij : i < j) (hj : j < w) :
    Earlier ps b r (a+i) (a+j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hi | rfl
    · exact (ih hi (by omega)).trans (h.follows _ hj)
    exact h.follows i hj

theorem Segment.side_eq (h : Segment ps p b r a w) (hi : i < w) (hj : j < w)
    (he : signature ps b r (a+i) = signature ps b r (a+j)) :
    (side b).testBit (a+i) = (side b).testBit (a+j) := by
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact (h.before lt hj).same he
  · rfl
  exact ((h.before gt hi).same he.symm).symm

end Windows

end ConductorDescent.Census24
