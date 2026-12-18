module

public import ConductorDescent.Applications.QuarterDigits
public import ConductorDescent.Applications.PanelPairs
public import ConductorDescent.Census24.PositiveReceipt

/-!
# A receipt for each parity parent

List the parents on the first side of a comparison followed
by the parents on the second. Each receives one compact
position list and a bound for its cardinality.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The compact table and cardinality bound for each parent. -/
abbrev Book := List (List ℕ × ℕ)

/-- Parent with the indicated position. -/
@[expose]
def host (g : Group) (i : ℕ) := (g.1 ++ g.2).getD i 0

/-- One complete row of the book. -/
@[expose]
def row (ds : Book) (i : ℕ) := ds.getD i ([],0)

/-- The sum of the proposed bounds. -/
@[expose]
def price (ds : Book) := Grid.total (fun i => (row ds i).2) ds.length

/-- The compact table and its count have been verified. -/
@[expose]
noncomputable def valid (g : Group) (ds : Book) (i : ℕ) :=
  Positive.receipt (host g i) (expand 8192 (row ds i).1) (row ds i).2

/-- Receipts in a consecutive range have been verified. -/
@[expose]
def Batch (g : Group) (ds : Book) (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → valid g ds i = true

/-- All the parents of one comparison have verified receipts. -/
structure Paid (g : Group) (ds : Book) : Prop where
  size : ds.length = g.1.length + g.2.length
  bound : ds.length ≤ 128
  done : Batch g ds 0 ds.length

variable {g : Group} {ds : Book} {lo mid hi : ℕ}

theorem batch (h : (List.range (hi-lo)).all (fun j => valid g ds (lo+j)) = true) :
    Batch g ds lo hi := by
  intro i hl hu
  rw [List.all_eq_true] at h
  simpa only [Nat.add_sub_of_le hl] using h (i-lo) (List.mem_range.mpr (by omega))

theorem Batch.join (h : Batch g ds lo mid) (k : Batch g ds mid hi) : Batch g ds lo hi := by
  intro i hl hu
  rcases Nat.lt_or_ge i mid with hm | hm
  · exact h i hl hm
  exact k i hm hu

theorem paid {n : ℕ} (h : Batch g ds 0 n) (he : ds.length = n)
    (hl : n = g.1.length + g.2.length) (hn : n ≤ 128) : Paid g ds :=
  ⟨he.trans hl,he.trans_le hn,he.symm ▸ h⟩

end ConductorDescent.Pentagon.Quarter
