module

public import ConductorDescent.Applications.ArcOrder
public import ConductorDescent.Applications.ArcStock
public import ConductorDescent.Applications.ArcKeys

/-!
# Reading the conditions for a representative

Test all rotations against the initial key. The arrangements
permitted by the two flags and the rotation inequalities
give exactly the comparison conditions used in the count.
-/

public section

namespace ConductorDescent.Pentagon.Parity

open Grid Binary OddCatalog Nineteen.SignedKeys


/-- All nine other rotations have at least the initial key. -/
@[expose]
def minimal (x : Bits) :=
  requireAll (fun j => flip (gt (leastCode x 0) (leastCode x (j+1)) 48)) 9

/-- The first n rotations are strictly larger. -/
@[expose]
def run (x : Bits) (n : ℕ) :=
  requireAll (fun j => gt (leastCode x (j+1)) (leastCode x 0) 48) n

/-- Combine the inventory and symmetry tests. -/
@[expose]
def accepted (x : Bits) := sizes x &&& whole x &&& early x &&& minimal x

variable {i : ℕ} {x : Bits}

theorem read_initial (hi : i < width) (x : Bits) :
    value (leastCode x 0) 48 i = lower (row x i) := by
  rw [read_least hi, spin_zero]

theorem read_run (hi : i < width) (x : Bits) (n : ℕ) :
    (run x n).testBit i = strict (row x i) n := by
  apply Bool.eq_iff_iff.mpr
  simp only [run, require_bit hi, polarity hi, read_least hi, spin_zero, strict,
    List.all_eq_true, List.mem_range, decide_eq_true_eq]

theorem admitted (hi : i < width) (h : (accepted x).testBit i = true) :
    Admits (value x 150 i) := by
  simp only [accepted, Nat.testBit_and, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hs,hc⟩,he⟩,hm⟩ := h
  obtain ⟨hf,hg,hh⟩ := early_bit hi he
  refine ⟨read_lt _ _ _, ⟨sized hi hs, complete_stock hi hc⟩, ?_, hf,hg,hh⟩
  intro j hj
  cases j with
  | zero => rw [spin_zero]
  | succ j =>
    have hv := (require_bit hi _ _).mp hm j (Nat.lt_of_succ_lt_succ hj)
    rw [le_bit hi, read_initial hi, read_least hi] at hv
    exact hv

end ConductorDescent.Pentagon.Parity
