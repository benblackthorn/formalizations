module

public import ConductorDescent.Census24.Multisets

/-!
# Orienting a binary split

Choose a column, preferring one with an odd multiplicity. A shift
by r exchanges its two halves. We keep the smaller code first.
The covering argument admits a tie as well.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Bits → Frame

/-- Selected column for the orientation, with zero as a fallback. -/
@[expose]
def pivot (a : Frame) : ℕ → ℕ
  | 0 => 0
  | j+1 => if Nat.beq (Nat.land (a j) 0x11111) 0 then pivot a j else j

/-- Allowed first halves of a particular column. -/
@[expose]
def options (h a : ℕ) (cut : Bool) : List ℕ :=
  (columnsOf h).filter fun x => fits a x && (!cut || Nat.ble (Nat.add x x) a)

/-- The list of choices at each position. -/
@[expose]
def splits (r : ℕ) (a : Frame) (j : ℕ) : List ℕ :=
  options (24/(2*r)) (a j) (Nat.beq j (pivot a r))

/-- A reading with the chosen half in the first position. -/
@[expose]
def Oriented (r : ℕ) (w : Word) (a : Frame) : Prop :=
  Reads r w a ∧ 2 * column (2*r) w (pivot a r) ≤ a (pivot a r)

variable {r j : ℕ} {a : Frame} {w : Word}

theorem pivot_lt (a : Frame) (hr : 0 < r) : pivot a r < r := by
  induction r with
  | zero => omega
  | succ j ih =>
    rw [pivot]
    split
    · cases j
      · simp [pivot]
      exact Nat.lt_succ_of_lt (ih (by omega))
    exact Nat.lt_succ_self _

theorem orient (hr : Step r) (ha : Reads r w a) :
    ∃ i < 2, Oriented r (shift ↑(r*i) w) a := by
  let k := pivot a r
  have hk : k < r := pivot_lt _ hr.pos
  by_cases h : 2 * column (2*r) w k ≤ a k
  · refine ⟨0, by decide, ?_⟩
    rw [Nat.mul_zero, Nat.cast_zero, show shift 0 w = w by funext x; simp [shift]]
    exact ⟨ha,h⟩
  refine ⟨1,by decide,?_⟩
  rw [Nat.mul_one]
  constructor
  · intro j hj
    rw [column_shift hr.dvd hj, Nat.add_mod_right, Nat.mod_eq_of_lt hj, ha _ hj]
  change 2 * column (2*r) (shift ↑r w) k ≤ a k
  rw [column_shift hr.double (by omega : k < 2*r),
    Nat.mod_eq_of_lt (by omega : k+r < 2*r)]
  have he := (ha k hk).trans (column_split hk w)
  omega

theorem Step.next (hr : Step r) : Step (2*r) ∨ 2*r = 24 := by
  rcases hr with rfl | rfl | rfl <;> simp [Step]

theorem Oriented.allowed (ha : Oriented r w a) (hw : Balanced w)
    (hr : Step r) (hj : j < r) : column (2*r) w j ∈ splits r a j := by
  simp only [splits, options, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, Nat.ble_eq, Nat.add_eq]
  refine ⟨actual_column hr.next (by omega) w,?_,?_⟩
  · rw [ha.1 _ hj, column_split hj, fits_column hw]
  by_cases he : j = pivot a r
  · subst j
    exact Or.inr (by rw [← two_mul]; exact ha.2)
  exact Or.inl (fun h => he (Nat.beq_eq.mp h))

end ConductorDescent.Census24
