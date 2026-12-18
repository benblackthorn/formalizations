module

public import ConductorDescent.Applications.ArcProposal
public import ConductorDescent.Applications.ArcMass

/-!
# Verifying one parity window

Read the proposed records at their advertised positions.
Test the physical counts, the symmetry conditions, the key
bounds, the adjacent comparisons and the stated total mass.
-/

public section

namespace ConductorDescent.Pentagon.Parity

open Grid Binary OddCatalog Nineteen.SignedKeys


/-- Simultaneous key bounds for one window. -/
@[expose]
def band (x : Bits) (lo hi : ℕ) :=
  flip (gt (fill lo) (leastCode x 0) 48) &&&
    (if hi < 2^48 then gt (fill hi) (leastCode x 0) 48 else space)

/-- The proposed codes to carry forward. -/
@[expose]
def hits (z : Record) := z.2.2.2.2.2.1

/-- Check one proposed bank and the positions of its reports. -/
@[expose]
def audit (z : Record) :=
  let x := raw z
  let w := z.2.2.1
  let m := 2^w-1
  let a := Scan.trace x 150 (hits z) z.2.2.2.2.2.2
  decide (w ≤ width) && decide (z.1 < 2^48) &&
    (((accepted x &&& band x z.1 z.2.1) &&& m) == m) &&
    (totalMass x w == z.2.2.2.1) &&
    Scan.ordered x (code x 0 false) (code x 0 true) 150 48 w a 0 space

private theorem inside {x : Bits} {lo hi i : ℕ}
    (hw : i < width) (hl : lo < 2^48) (ht : (band x lo hi).testBit i = true) :
    lo ≤ lower (row x i) ∧ lower (row x i) < hi := by
  rw [band, Nat.testBit_and, Bool.and_eq_true, le_bit hw, read_fill hw hl] at ht
  rw [← read_initial hw]
  refine ⟨ht.1,?_⟩
  by_cases hh : hi < 2^48
  · have hu := ht.2
    rwa [ite_eq_left hh, polarity hw, read_fill hw hh] at hu
  exact (read_lt _ _ _).trans_le (Nat.le_of_not_gt hh)

theorem checked (z : Record) (h : audit z = true) : Region z.1 z.2.1 z.2.2.2.1 (hits z) := by
  simp only [audit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hw,hl⟩,hh⟩,hn⟩,hs⟩ := h
  refine region_of_bank (Scan.sorted hw hs) ?_ ((mass_sum hw _).trans hn)
  intro i hi
  have hi' := hi.trans_le hw
  have hv := tested hh (mask_bit hi)
  rw [Nat.testBit_and, Bool.and_eq_true] at hv
  obtain ⟨h₁,h₂⟩ := inside hi' hl hv.2
  have he (b : Bool) : value (code (raw z) 0 b) 48 i = key (row (raw z) i) b := by
    rw [read_code hi', spin_zero]
  exact ⟨admitted hi' hv.1,h₁,h₂,he false,he true,fun _ => space_bit hi',rfl⟩

end ConductorDescent.Pentagon.Parity
