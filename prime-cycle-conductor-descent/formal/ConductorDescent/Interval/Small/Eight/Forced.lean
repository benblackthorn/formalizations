module

public import ConductorDescent.Interval.Small.Eight.Runs
public import ConductorDescent.Interval.Small.Nine.Filter

/-!
# What a match of the two quotient sums can contain
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}


/-- A list of eight exponents with two masks splitting the sites into four pairs. -/
structure Index where
  /-- Index of the exponent list among the 718 possibilities. -/
  n : ℕ
  /-- Mask dividing the eight sites into two halves. -/
  x : ℕ
  /-- Second mask cutting each half into two pairs. -/
  y : ℕ
  hn : n < 718
  first : x ∈ masks
  second : y ∈ masks
  good : split x y = true

namespace Index

open NineSites (dot matrix accept matched)

/-- Uncentered sum for the quotient of order two. -/
@[expose]
def low (r : Index) : ℕ := dot (matrix (word r.n)) (select (across r.x))

/-- Uncentered weighted sum for the chosen quotient of order four. -/
@[expose]
def high (r : Index) (cyc : Bool) : ℕ :=
  dot (matrix (word r.n)) (selector cyc r.x r.y)

/-- Signed deviation of the order-four sum from its bound. -/
@[expose]
def fine (r : Index) (cyc : Bool) : ℤ := (r.high cyc : ℤ) - bound

/-- Signed deviation of the order-two sum from its threshold. -/
@[expose]
def coarse (r : Index) : ℤ := (r.low : ℤ) - threshold

theorem initial_ok (r : Index) :
    accept labelD r.low threshold
      ((masks.filter (split r.x)).all (refined r.n (matrix (word r.n)) r.x)) = true := by
  have h := complete.checked
  unfold run at h
  have hit : r.n ∈ List.range' 0 718 := by
    rw [← List.range_eq_range']
    exact List.mem_range.mpr r.hn
  exact List.all_eq_true.mp (List.all_eq_true.mp h _ hit) _ r.first

theorem paired {r s : Index} (eq : r.coarse = -s.coarse) :
    accept labelC (r.high true) bound (cyclicList r.n (r.high true)) = true ∧
    accept labelV (r.high false) bound (kleinList r.n r.x r.y) = true := by
  have h := (matched eq r.initial_ok s.initial_ok).1
  exact Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp h r.y (List.mem_filter.mpr ⟨r.second,r.good⟩))

theorem cyclic {r s : Index} (eq : r.coarse = -s.coarse)
    (full : r.fine true = -s.fine true) :
    r.n ≤ 700 ∧ s.n ≤ 700 ∨ r.n = 716 ∧ s.n = 716 := by
  have h := matched full (paired eq).1 (paired (by rw [eq,neg_neg])).1
  unfold cyclicList at h
  have key : (if r.high true < bound then bound-r.high true else r.high true-bound) =
      (if s.high true < bound then bound-s.high true else s.high true-bound) := by
    unfold fine at full
    split_ifs <;> omega
  rw [key] at h
  by_cases p : isolated (if s.high true < bound then bound-s.high true else s.high true-bound)
  · exact .inr (by simpa only [ite_eq_left p, beq_iff_eq] using h)
  exact .inl (by simpa only [ite_eq_right p, decide_eq_true_eq] using h)

theorem klein {r s : Index} (eq : r.coarse = -s.coarse)
    (full : r.fine false = -s.fine false) :
    r.n = 0 ∨ r.n = 716 ∨ r.n = 700 ∧ spread r.x r.y = true := by
  have h := (matched full (paired eq).2 (paired (by rw [eq,neg_neg])).2).1
  simpa [kleinList, or_assoc] using h

end Index

end ConductorDescent.Interval.Small.EightSites
