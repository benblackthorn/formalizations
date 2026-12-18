module

public import ConductorDescent.Applications.PentagonAdmit
public import ConductorDescent.Applications.PentagonFactors
public import ConductorDescent.Applications.PentagonModular
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Reducing a linear sample in parallel

Allow space for the sum of all three-bit cell contributions
before reducing in the prime field. The width depends only
on the size of the grid.
-/

public section

namespace ConductorDescent.Pentagon.Check

open Binary Grid OddCatalog Nineteen.SignedKeys


/-- Extra places in a linear form before reduction. -/
@[expose]
def extra (s : Stage) := if s.cells ≤ 64 then 9 else if s.cells ≤ 128 then 10 else 14

private theorem capacity {s : Stage} (hs : s.Basis) (hq : s.q ≤ 100) :
    s.cells*7 < 2^extra s ∧ 8 ≤ 2^extra s := by
  have hk := hs.resolution
  have hc : s.cells ≤ 2000 := by
    rw [Stage.cells, Stage.alphabet]
    exact Nat.mul_le_mul (by omega : s.k ≤ 4) (Nat.mul_le_mul_left 5 hq)
  unfold extra
  split_ifs <;> omega

namespace Sheet

/-- The first-half contribution to an evaluation. -/
@[expose]
def linear (b : Sheet) (s : Stage) (h : ℕ) (rev : Bool) :=
  residue s.p s.places (extra s)
    (linearForm 3 b.lower (s.coefficient h rev) s.cells)

variable {s : Stage} {b : Sheet} {i : ℕ}

private theorem bound (hs : s.Basis) (hq : s.q ≤ 100) (y : ℕ → Bits) (i h : ℕ) (rev : Bool) :
    (∑ j ∈ Finset.range s.cells, value (y j) 3 i * s.coefficient h rev j) <
      s.p * 2^extra s := by
  have hu : (∑ j ∈ Finset.range s.cells, value (y j) 3 i * s.coefficient h rev j) ≤
      ∑ _ ∈ Finset.range s.cells, 7 * s.p := by
    refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul (Nat.le_of_lt_succ (read_lt _ 3 _)) ?_
    exact (Nat.mod_lt _ hs.ppos).le
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Nat.mul_assoc, Nat.mul_comm _ s.p] at hu
  exact hu.trans_lt (Nat.mul_lt_mul_of_pos_left (capacity hs hq).1 hs.ppos)

theorem read_linear (hi : i < width) (hs : s.Basis) (hq : s.q ≤ 100)
    (b : Sheet) (h : ℕ) (rev : Bool) :
    value (b.linear s h rev) s.places i = s.linear (b.code s i) h rev := by
  have hm : s.p * 2^extra s ≤ 2^(s.places + extra s) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hs.fits
  have hg (j : ℕ) (_ : j < s.cells) : s.coefficient h rev j * 2^3 ≤ 2^(s.places + extra s) :=
    (Nat.mul_le_mul (Nat.mod_lt _ hs.ppos).le (capacity hs hq).2).trans hm
  have hb := bound hs hq b.lower i h rev
  have he := read_linearForm hi (by decide : 0 < 3) _ _ hg (hb.trans_le hm)
  rw [linear, read_residue hi hs.fits (he.trans_lt hb), he, Stage.linear, total_eq]
  exact congrArg (· % s.p) (Finset.sum_congr rfl fun j hj => by
    rw [read_lower _ _ (Finset.mem_range.mp hj)])

end Sheet

end ConductorDescent.Pentagon.Check
