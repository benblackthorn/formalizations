module

public import ConductorDescent.Interval.MomentIndex

/-!
# Using the common colour shift

A shift of all colours of a grade multiplies its two
moments by the same seventh root. Index the shifted pairs
by their first coordinate.
-/

public section

namespace ConductorDescent.Interval.Moment

universe u v

open Finset Digits Triad

/-- Multiply both moments by a seventh root. -/
@[expose]
def shift (i : Fin 7) (x : Data) : Data := (chi i * x.1, chi i * x.2)

/-- Move the first logarithm to the first sector of length 104. -/
@[expose]
def offset (x : Data) : Fin 7 := -Fin.ofNat 7 (x.1.val / 104)

/-- The normalized copies of the candidate entries. -/
@[expose]
def reps (xs : List Data) : List Data :=
  (xs.map fun x => shift (offset x) x).eraseDups

theorem representative {xs : List Data} {x : Data} (m : x ∈ xs) :
    shift (offset x) x ∈ reps xs :=
  List.mem_eraseDups.mpr (List.mem_map.mpr ⟨x,m,rfl⟩)

/-- Every shift has an entry in the proposed table. -/
@[expose]
def covers (t : ℕ) (xs : List Data) : Bool :=
  xs.all fun x => decide (∀ i : Fin 7,
    present t (shift i x).1 = true ∧ lookup t (shift i x).1 = (shift i x).2)

theorem covered {t : ℕ} {xs : List Data} {x : Data} (h : covers t xs = true)
    (m : x ∈ xs) (i : Fin 7) :
    present t (shift i x).1 = true ∧ lookup t (shift i x).1 = (shift i x).2 :=
  of_decide_eq_true (List.all_eq_true.mp h _ m) i

/-- All first coordinates in index order. -/
@[expose]
def keys : List K := (List.finRange 729).map fun i => ⟨i.val, Nat.le_of_lt_succ i.isLt⟩

/-- All filled entries of the table. -/
@[expose]
def readout (t : ℕ) : List Data :=
  (keys.filter (present t)).map fun x => (x,lookup t x)

theorem readout_mem {t : ℕ} {x : Data}
    (h : present t x.1 = true ∧ lookup t x.1 = x.2) : x ∈ readout t := by
  have mem : x.1 ∈ keys :=
    List.mem_map.mpr ⟨⟨x.1.val, Nat.lt_succ_of_le x.1.bound⟩, List.mem_finRange _, rfl⟩
  exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨mem,h.1⟩, Prod.ext rfl h.2⟩

end ConductorDescent.Interval.Moment
