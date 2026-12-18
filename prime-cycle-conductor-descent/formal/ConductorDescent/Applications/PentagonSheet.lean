module

public import ConductorDescent.Applications.PentagonPredicates
public import ConductorDescent.Applications.PentagonHistory
import ConductorDescent.Applications.PentagonWeighted

/-!
# Looking up earlier records

Only some of the parents are used in a given bank. Use
the supplied list to find matching indices. Requiring a hit
in every row makes all these lookups exact, even if the list
contains repetitions or omits some parents.
-/

public section

namespace ConductorDescent.Pentagon.Check

open Binary Grid OddCatalog Nineteen.SignedKeys


/-- The word columns and a list of parent indices used in this bank. -/
structure Sheet where
  /-- Bit columns of the row codes, each in 4096-bit chunks with the lowest first. -/
  data : List (List ℕ)
  /-- Candidate parent indices to compare with the address in each row code. -/
  ids : List ℕ

namespace Sheet

variable (b : Sheet) (s : Stage)

/-- Columns of the raw code. -/
@[expose]
def raw : Bits := ColumnBank.column b.data

/-- Read one row code. -/
@[expose]
def code (i : ℕ) := value b.raw s.length i

/-- Rows in which the parent index is j, with bounds checked. -/
@[expose]
def names (j : ℕ) :=
  if j < s.parents.length ∧ j < 2^address
  then agrees (slice b.raw s.span) (fill j) address else 0

/-- Positions at which the parent was found. -/
@[expose]
def found := collect (b.names s) b.ids

/-- Read a function of the selected parent. -/
@[expose]
def fetch (f : ℕ → ℕ) : Bits := fun k =>
  collect (fun j => if (f (s.parents.getD j 0)).testBit k then b.names s j else 0) b.ids

variable {b : Sheet} {s : Stage} {i : ℕ}

private theorem index_read (b : Sheet) (s : Stage) (i : ℕ) :
    value (slice b.raw s.span) address i = s.index (b.code s i) :=
  read_slice _ (show s.span+address ≤ s.length from le_rfl)

theorem named (hi : i < width) {j : ℕ} (h : (b.names s j).testBit i = true) :
    j < s.parents.length ∧ s.index (b.code s i) = j := by
  rw [names] at h
  split at h
  · next hj =>
    rw [agrees_bit hi, index_read, read_fill hi hj.2] at h
    exact ⟨hj.1, h⟩
  simp at h

theorem listed (hi : i < width) (h : (b.found s).testBit i = true) :
    s.index (b.code s i) < s.parents.length := by
  obtain ⟨j, _, hj⟩ := (collect_bit _ _ _).mp h
  obtain ⟨hu, he⟩ := named hi hj
  rwa [he]

theorem fetch_bit (hi : i < width) (h : (b.found s).testBit i = true) (f : ℕ → ℕ) (k : ℕ) :
    (b.fetch s f k).testBit i = (f (s.source (b.code s i))).testBit k := by
  apply Bool.eq_iff_iff.mpr
  rw [fetch, collect_bit, Stage.source]
  constructor
  · rintro ⟨j, _, hj⟩
    split at hj
    · next he => rwa [(named hi hj).2]
    simp at hj
  intro he
  obtain ⟨j, hm, hj⟩ := (collect_bit _ _ _).mp h
  rw [(named hi hj).2] at he
  exact ⟨j, hm, by rwa [ite_eq_left he]⟩

theorem read_fetch (hi : i < width) (h : (b.found s).testBit i = true)
    (f : ℕ → ℕ) {n : ℕ} (hf : f (s.source (b.code s i)) < 2^n) :
    value (b.fetch s f) n i = f (s.source (b.code s i)) := by
  refine Eq.trans ?_ (read_fill hi hf)
  exact rank_congr fun j _ => (fetch_bit hi h f j).trans (fill_bit hi _ _).symm

end Sheet

end ConductorDescent.Pentagon.Check
