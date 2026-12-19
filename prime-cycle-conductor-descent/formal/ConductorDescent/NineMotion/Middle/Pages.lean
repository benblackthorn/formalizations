module

public import ConductorDescent.NineMotion.Middle.Starter

/-!
# The initial pages

Vary the first ten ternary digits within a page. The other three
digits and the leading field give 54 pages. The proofs check the
keys themselves for validity and strict order, so completeness
does not depend on how a page was generated.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Scan.Pages

open Finset Lanes

/-- Number of choices for the ten varying ternary digits on each page. -/
@[expose] def size := 59049
/-- Repeat a block of w bits 3^n times. Each step appends two copies
of the preceding word, so the kernel only needs shifts and additions. -/
@[expose] def repeatBlock (x w : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 =>
    let t := repeatBlock x w n
    let d := 3^n*w
    t + (t <<< d) + (t <<< (2*d))

/-- Digit i is zero for the first 3^i fields in each period of 3^(i+1). -/
@[expose] def base (i : ℕ) : ℕ :=
  repeatBlock (stripe (3^i) 32) (3^(i+1)*32) (9-i)
/-- Fill the first i variable digits across the fields of a page. -/
@[expose] def word10 : ℕ → ℕ
  | 0 => 0
  | i+1 => word10 i + (base i <<< (2*i+3^i*32)) + (base i <<< (2*i+1+2*3^i*32))
/-- The fixed high digits determined by the page number. -/
@[expose] def top (p : ℕ) := p%3 + 4*(p/3%3) + 16*(p/9%3) + 64*(2+p/27)
/-- All skew words on page p, one per 32-bit field. -/
@[expose] def page (p : ℕ) := word10 10 + (stripe size 32 * top p <<< 20)
/-- Number of words on page p that pass the first tests. -/
@[expose] def howmany (p : ℕ) := Lanes.count size 32 (sweep size 32 (page p))

/-- Inclusive lower bound on the integer keys of page p. -/
@[expose] def start (p : ℕ) := top p * 2^20

/-- Exclusive upper bound on the integer keys of page p. -/
@[expose] def finish (p : ℕ) := (top p + 1) * 2^20

/-- A page certificate states how many keys fail the preliminary tests. -/
@[expose] def checked (p m : ℕ) : Prop :=
  starter size 32 (page p) = stripe size 32 ∧
  ascending size 32 (page p) 28 true = stripe (size-1) 32 ∧
  start p ≤ item 32 (page p) 0 ∧
  item 32 (page p) (size-1) < finish p ∧
  howmany p + m = size

instance (p m : ℕ) : Decidable (checked p m) := by unfold checked; infer_instance

theorem tally {p m : ℕ} (h : checked p m) :
    Tally removed (start p) (finish p) m := by
  classical
  obtain ⟨good,inc,first,last,hc⟩ := h
  let f := item 32 (page p)
  have sorted {i j : ℕ} (hi : i < j) (hj : j < size) : f i < f j :=
    strict (by decide) inc hi hj
  have lohi (r) (hr : r < size) : start p ≤ f r ∧ f r < finish p := by
    constructor
    · by_cases hz : r = 0
      · subst r
        exact first
      exact first.trans (sorted (by omega) hr).le
    by_cases hz : r = size-1
    · subst r
      exact last
    exact (sorted (show r < size-1 by omega) (by decide)).trans last
  let alive := fun i => live (f i)
  have total := card_filter_add_card_filter_not (s := range size) alive
  have hy : howmany p = ((range size).filter alive).card :=
    number (by decide : 0 < 32) (by decide) alive fun _ hr => sweep_bit (by decide) _ hr
  rw [card_range,← hy] at total
  refine Tally.list f (Nat.add_left_cancel (total.trans hc.symm)) ?_ ?_
  · intro r hr
    obtain ⟨mem,hn⟩ := mem_filter.mp hr
    have hi := mem_range.mp mem
    obtain ⟨left,right⟩ := lohi r hi
    exact ⟨left,right,(starter_bit (by decide) _ hi).mp (by rw [good,one (by decide) hi]),hn⟩
  intro i _ j hj hi
  exact sorted hi (mem_range.mp (mem_filter.mp hj).1)

end ConductorDescent.NineMotion.Middle.Scan.Pages
