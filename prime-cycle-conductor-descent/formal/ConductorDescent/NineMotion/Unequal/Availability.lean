module

public import ConductorDescent.NineMotion.Unequal.HoleCoverage
public import ConductorDescent.Applications.TwinSupply
import ConductorDescent.Applications.CriticalProducts

/-!
# Reading available sites

If H is a set of absent lags and U is the ten-site mask, then
every site of the other factor must avoid U−H. Counting the
available sites leaves at most six beyond the required size.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

open Pentagon.Binary Triples Finset

variable {i j : ℕ}

private theorem length_range (p : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter p).length =
      ∑ j ∈ range n, if p j then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, sum_range_succ, ih]
    cases h : p n <;> simp [h]

theorem missing_length (i : ℕ) : (missing i).length = (holesAt i).card := by
  rw [missing, length_range, OddCatalog.sum_sites, ← card_filter]
  rfl

theorem counts (f : ℕ → ℕ) (i : ℕ) :
    tally i ((List.range 29).map f) = (read f i).card := by
  have hh (n) : tally i ((List.range n).map f) =
      ∑ j ∈ range n, if (f j).testBit i then 1 else 0 := by
    induction n with
    | zero => simp [tally]
    | succ n ih =>
      rw [List.range_succ, List.map_append, tally_append, sum_range_succ, ih]
      simp [tally, digit]
  rw [hh, OddCatalog.sum_sites, ← card_filter]
  rfl

private theorem blocked_bit (hs : List ℕ) (j k : ℕ) :
    (blocked j hs).testBit k = true ↔
      ∃ h ∈ hs, (ten ((j+h)%29)).testBit k = true := by
  induction hs with
  | nil => simp [blocked]
  | cons h hs ih =>
    rw [blocked, Nat.testBit_or, Bool.or_eq_true, ih]
    simp

private theorem blocked_mem (t : ZMod 29) (i k : ℕ) :
    (blocked t.val (missing i)).testBit k = true ↔
      t ∈ differenceSet (Twin.seed k) (holesAt i) := by
  rw [blocked_bit, mem_differenceSet]
  constructor
  · rintro ⟨j, hj, ht⟩
    rw [missing, List.mem_filter, List.mem_range] at hj
    refine ⟨j, ?_, t+j, ?_, add_sub_cancel_right _ _⟩
    · rw [holesAt, mem_read, ZMod.val_natCast_of_lt hj.1]
      exact hj.2
    rw [Twin.seed, mem_read, ZMod.val_add, ZMod.val_natCast_of_lt hj.1]
    exact ht
  rintro ⟨y, hy, x, hx, rfl⟩
  refine ⟨y.val, List.mem_filter.mpr ⟨List.mem_range.mpr y.val_lt, mem_read.mp hy⟩, ?_⟩
  rw [← ZMod.val_add, sub_add_cancel]
  exact mem_read.mp hx

/-- A possible second factor must be contained in this set. -/
@[expose]
def free (H U : Part) : Part := (differenceSet U H)ᶜ

theorem positions_count (i : ℕ) (hj : j < 24739) :
    tally j (positions (missing i)) = (free (holesAt i) (Twin.seed j)).card := by
  rw [positions, counts]
  apply congrArg Finset.card
  ext x
  rw [mem_read, outside_bit, and_iff_right hj, blocked_mem, free, mem_compl]

theorem free_upper (hi : i < 4914) (hj : j < 24739) :
    (free (holesAt i) (Twin.seed j)).card ≤ 14 - (holesAt i).card + 6 := by
  have hh := hole_size hi
  have ht := (Twin.normal_seed hj).card
  have hm := difference_lower (S := Twin.seed j) (T := holesAt i) (by omega) (by omega)
  rw [free, card_compl, ZMod.card]
  omega

end ConductorDescent.NineMotion.Unequal
