module

public import ConductorDescent.Applications.PentagonFactors
public import ConductorDescent.Applications.PentagonSlices

/-!
# Reading the retained record of a child

The count fields of a reported child display its entire
frame. Both histories and the activity bit occupy separate
higher places.
-/

public section

namespace ConductorDescent.Pentagon.Grid

open Binary


theorem cell_small (x i : ℕ) : cell x i < 2^3 := piece_lt _ _ _

theorem cell_end {i n : ℕ} (hi : i < n) : i*3+3 ≤ n*3 := by omega

theorem Displays.recorded {q k x : ℕ} {F : Frame q k} (h : Displays x F)
    (hx : x < 2^(k*(5*q)*3)) (past l r d : ℕ) :
    Displays (record (k*(5*q)*3) past x l r d) F := by
  intro j hj i hi
  have ht : j*(5*q)+i < k*(5*q) := by
    have he := Nat.mul_le_mul_right (5*q) hj
    rw [Nat.succ_mul] at he
    omega
  rw [record, cell, early hx _ (cell_end ht)]
  exact h j hj i hi

theorem record_fields {span past layout l r d : ℕ} (hx : layout < 2^span)
    (hl : l < 2^past) (hr : r < 2^past) (hd : d < 2^1) :
    let y := record span past layout l r d
    piece y span past = l ∧ piece y (span+past) past = r ∧
      piece y (span+past+past) 1 = d := by
  dsimp only [record]
  constructor
  · exact (later hx _ 0 past).trans (first_field hl _)
  constructor
  · rw [later hx]
    exact (later hl _ 0 past).trans (first_field hr _)
  rw [Nat.add_assoc, later hx, later hl, second_field hr hd]

namespace Stage

variable {s : Stage} {x : ℕ} {F : Frame s.q (2*s.k)}

theorem rest_small (s : Stage) (x i : ℕ) : s.rest x i < 2^3 :=
  lt_of_le_of_lt (Nat.sub_le _ _) (cell_small _ _)

theorem other_small (s : Stage) (x : ℕ) : s.other x < 2^s.span :=
  pack_lt (by decide : 0 < 3) (fun i _ => s.rest_small x i)

theorem next_small (s : Stage) (x : ℕ) : s.next x < 2^(s.span+s.span) :=
  join_lt (piece_lt _ _ _) (s.other_small x)

theorem full_span (s : Stage) : s.span+s.span = (2*s.k)*(5*s.q)*3 := by
  rw [span, cells, alphabet, ← two_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]

theorem Represents.display (h : s.Represents x F) : Displays (s.next x) F := by
  intro j hj d hd
  by_cases he : j < s.k
  · have ht : s.position j d * 3 + 3 ≤ s.span := cell_end (position_lt he hd)
    change cell (s.next x) (s.position j d) = _
    rw [next, cell, early (piece_lt x 0 s.span) _ ht, low_piece _ ht]
    exact h.first j he d hd
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt he)
  have hu : u < s.k := by omega
  have ht : ((s.k+u)*(5*s.q)+d)*3 = s.span+s.position u d*3 := by
    rw [Nat.add_mul s.k u, Nat.add_assoc, Nat.add_mul, span, cells, position, alphabet]
  rw [next, cell, ht, later (piece_lt x 0 s.span), other,
    piece_pack (by decide) (fun i _ => s.rest_small x i) (position_lt hu hd),
    h.last hu hd, Nat.cast_add, add_comm (↑s.k : ZMod (2*s.k))]

theorem Represents.output (h : s.Represents x F) : Displays (s.emit x) F := by
  have hb := s.next_small x
  rw [full_span] at hb
  rw [emit, full_span]
  exact h.display.recorded hb _ _ _ _

theorem key_small (b : s.Basis) (x : ℕ) (back : Bool) : s.key x back < 2^s.keyBits := by
  have he (h : ℕ) : s.entry x back h < s.p := by
    rw [entry]
    split
    · exact Nat.mod_lt _ b.ppos
    exact score_lt b _ _
  exact join_lt (pack_lt b.places (fun h _ => (he h).trans_le b.fits)) (piece_lt _ _ _)

end Stage

end ConductorDescent.Pentagon.Grid
