module

public import ConductorDescent.Applications.PentagonCanonical

/-!
# Opposite histories of the two rows

Retain the complete pair of histories on each reported
row. A pair with a nonplain row has at least one active row.
For matching children of partners the histories agree after
exchanging forward and opposite.
-/

public section

namespace ConductorDescent.Pentagon.Grid

open Binary


/-- The two records agree after exchanging the two histories. -/
structure Joined (span past r t : ℕ) : Prop where
  first : piece r span past = piece t (span+past) past
  second : piece r (span+past) past = piece t span past
  active : piece r (span+past+past) 1 = 1 ∨ piece t (span+past+past) 1 = 1

/-- A displayed pair with opposite histories. -/
@[expose]
def Partners {q k : ℕ} (past : ℕ) (rows : List ℕ) (F G : Frame q k) : Prop :=
  ∃ r ∈ rows, ∃ t ∈ rows, Displays r F ∧ Displays t G ∧ Joined (k*(5*q)*3) past r t

theorem swapped {q k : ℕ} [NeZero q] [NeZero k] {F G : Frame q k} (h : Linked F G) :
    Linked G F := by
  intro j a d e hd
  rw [add_comm, h j a d e hd, add_comm]

namespace Stage

variable {s : Stage} {x y : ℕ} {F G : Frame s.q (2*s.k)}

theorem corresponding [NeZero s.q] [NeZero s.k] (b : s.Basis) (hx : s.Represents x F)
    (hy : s.Represents y G) (hg : Linked F G)
    (hj : Joined s.span s.past (s.source x) (s.source y)) : Scan.Match s.test x y := by
  have hl : s.key x false = s.key y true := by
    rw [key, key, pack_congr (w := s.places) (n := 4) (hx.paired hy b hg)]
    exact congrArg (fun u => pack s.places (s.entry y true) 4 + 2^(4*s.places)*u) hj.first
  have hr : s.key x true = s.key y false := by
    rw [key, key, pack_congr (w := s.places) (n := 4) (hy.paired hx b (swapped hg))]
    exact congrArg (fun u => pack s.places (s.entry x true) 4 + 2^(4*s.places)*u) hj.second
  refine ⟨hl, hr, ?_, hj.active⟩
  simp only [test, hl, hr, min_comm]

private theorem fields_of_output (b : s.Basis) (x : ℕ) :
    let a := s.span+s.span
    let k := s.keyBits
    piece (s.emit x) a k = s.key x false ∧
    piece (s.emit x) (a+k) k = s.key x true ∧
    piece (s.emit x) (a+k+k) 1 = s.active x :=
  record_fields (s.next_small x) (key_small b x false) (key_small b x true) (piece_lt _ _ 1)

theorem joined_output (b : s.Basis) (h : Scan.Match s.test x y) :
    Joined ((2*s.k)*(5*s.q)*3) s.keyBits (s.emit x) (s.emit y) := by
  obtain ⟨hx, hx', ha⟩ := fields_of_output b x
  obtain ⟨hy, hy', hb⟩ := fields_of_output b y
  rw [← s.full_span]
  refine ⟨hx.trans (h.left.trans hy'.symm), hx'.trans (h.right.trans hy.symm), ?_⟩
  rw [ha, hb]
  exact h.active

end Stage

end ConductorDescent.Pentagon.Grid
