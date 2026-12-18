module

public import ConductorDescent.Census24.Fibres
public import ConductorDescent.Census24.Storage

/-!
# Reassembling the parent bounds

A node stores two frames, with twenty bits per column. We bound
the union of the corresponding fibres by the sum of their sizes.
Repeated nodes in a list can only increase this bound.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Bits → Frame

/-- Two packed frames at the same level. -/
abbrev Node := ℕ × ℕ

/-- Read a frame from twenty-bit columns. -/
@[expose]
def columns (a : ℕ) : Frame := fetch 20 a

/-- Store the first r columns, truncating any extraneous high bits. -/
@[expose]
def store (r : ℕ) (a : Frame) : ℕ := table 20 (fun i => a i % 2^20) 0 r

/-- The fibre specified by a node. -/
@[expose]
noncomputable def atNode (r : ℕ) (p : Node) : Finset Words :=
  fibre r (columns p.1) (columns p.2)

/-- All solutions represented by at least one listed node. -/
@[expose]
noncomputable def family (r : ℕ) (ps : List Node) : Finset Words :=
  ps.toFinset.biUnion (atNode r)

/-- Sum of the fibre sizes. -/
@[expose]
noncomputable def total (r : ℕ) (ps : List Node) : ℕ :=
  (ps.map (fun p => (atNode r p).card)).sum

variable {r : ℕ} {a : Frame} {w : Word}

private theorem small (hw : Balanced w) (r j : ℕ) : column r w j < 2^20 := by
  have h0 := bin_le hw r j 0
  have h1 := bin_le hw r j 1
  have h2 := bin_le hw r j 2
  have h3 := bin_le hw r j 3
  have h4 := bin_le hw r j 4
  change bin r w j 0 + 16 * (bin r w j 1 + 16 * (bin r w j 2 +
    16 * (bin r w j 3 + 16 * bin r w j 4))) < 1048576
  omega

theorem Reads.stored (ha : Reads r w a) (hw : Balanced w) :
    Reads r w (columns (store r a)) := by
  intro j hj
  rw [columns, store, fetch_table _ _ (fun _ => Nat.mod_lt _ (by decide : 0 < 2^20)) hj,
    Nat.zero_add, ha _ hj, Nat.mod_eq_of_lt (small hw _ _)]

theorem family_le (r : ℕ) (ps : List Node) : (family r ps).card ≤ total r ps := by
  induction ps with
  | nil => simp [family, total]
  | cons p ps ih =>
    have he : family r (p::ps) = atNode r p ∪ family r ps := by
      simp only [family, List.toFinset_cons, biUnion_insert]
    rw [he]
    refine (card_union_le _ _).trans ?_
    exact Nat.add_le_add_left ih _

theorem total_append (r : ℕ) (ps qs : List Node) :
    total r (ps ++ qs) = total r ps + total r qs := by
  simp [total]

theorem leaf_total (ps : List Node) : total 24 ps ≤ ps.length := by
  induction ps with
  | nil => simp [total]
  | cons p ps ih =>
    rw [List.length_cons, Nat.add_comm]
    exact Nat.add_le_add (leaf _ _) ih

end ConductorDescent.Census24
