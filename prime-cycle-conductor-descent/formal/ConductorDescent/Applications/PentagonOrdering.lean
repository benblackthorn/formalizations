module

public import ConductorDescent.Applications.PentagonBlocks
public import ConductorDescent.Applications.PentagonCode

/-!
# Reading both orientations as integers

The two children give packed integers whose sum is the packed
parent array. The first lies at or below their midpoint. In a fixed
parent fiber either integer therefore determines the full code.
-/

public section

namespace ConductorDescent.Pentagon.Count

open Grid Binary


variable {s : Stage} {x y : ℕ}

/-- Read the array of the indicated child as a single integer. -/
@[expose]
def number (s : Stage) (b : Bool) (x : ℕ) :=
  if b then s.other x else piece x 0 s.span

private theorem packed (s : Stage) (x : ℕ) :
    pack 3 (cell x) s.cells = piece x 0 s.span := by
  have hu : piece x 0 s.span < 2^(s.cells*3) := piece_lt _ _ _
  refine Eq.trans ?_ (pack_piece (by decide) hu)
  refine pack_congr fun i hi => ?_
  exact (low_piece x (show i*3+3 ≤ s.span by rw [Stage.span]; omega)).symm

theorem same_number (b : s.Basis) {v w : Bool} (he : block s v x = block s w y) :
    number s v x = number s w y := by
  have hr (x : ℕ) (v : Bool) :
      number s v x = pack 3 (fun i => if v then s.rest x i else cell x i) s.cells := by
    cases v
    · exact (packed s x).symm
    rfl
  rw [hr, hr]
  refine pack_congr fun i hi => ?_
  obtain ⟨j, hj, d, hd, rfl⟩ := Stage.index_position b hi
  exact congrFun (congrFun he ⟨j,hj⟩) ⟨d,hd⟩

theorem total_number (hx : s.Admits x) :
    number s false x + number s true x = piece (s.source x) 0 s.span := by
  have hh (n : ℕ) (hn : n ≤ s.cells) :
      pack 3 (cell x) n + pack 3 (s.rest x) n = pack 3 (cell (s.source x)) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pack, pack, pack, Nat.add_add_add_comm, ih (by omega), ← Nat.mul_add,
        Stage.rest, Nat.add_sub_of_le (hx.within _ hn)]
  rw [← packed, ← hh _ le_rfl, packed]
  rfl

theorem number_le (hx : s.Admits x) : number s false x ≤ number s true x :=
  hx.ordered

theorem recover (hx : s.Admits x) : number s false x + 2^s.span * s.index x = x := by
  have hh : x / 2^s.span < 2^address := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← pow_add]
    exact hx.small
  change piece x 0 s.span + 2^s.span * piece x s.span address = x
  rw [piece, Nat.shiftRight_zero, piece, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hh,
    Nat.mod_add_div]

end ConductorDescent.Pentagon.Count
