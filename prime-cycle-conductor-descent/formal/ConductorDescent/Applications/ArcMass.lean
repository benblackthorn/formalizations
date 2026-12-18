module

public import ConductorDescent.Applications.ArcAdmit
public import ConductorDescent.Applications.NativeOrientation

/-!
# Summing rotation multiplicities

The prefix tests through one, four and nine rotations specify
the covered span. Double that span at each row and double it
again for rows with two distinct reflected copies.
-/

public section

namespace ConductorDescent.Pentagon.Parity

open Grid Binary OddCatalog Nineteen.SignedKeys


/-- Total mass of the first w rows. -/
@[expose]
def totalMass (x : Bits) (w : ℕ) :=
  let d := doubled x
  let cost := fun r => pop (r &&& (2^w-1))
  let both := fun r => cost r + cost (r &&& d)
  2 * (w + cost d + both (run x 1) + 3*both (run x 4) + 5*both (run x 9))

private theorem expansion : ∀ d a b c : Bool,
    2*(1+d.toNat)*(1+a.toNat+3*b.toNat+5*c.toNat) =
      2*(1+d.toNat + (a.toNat+(a && d).toNat) + 3*(b.toNat+(b && d).toNat) +
        5*(c.toNat+(c && d).toNat)) := by decide

private theorem row_mass {i : ℕ} (hi : i < width) (x : Bits) :
    mass (value x 150 i) =
      2*(1+((doubled x).testBit i).toNat +
        (((run x 1).testBit i).toNat + ((run x 1 &&& doubled x).testBit i).toNat) +
        3*(((run x 4).testBit i).toNat + ((run x 4 &&& doubled x).testBit i).toNat) +
        5*(((run x 9).testBit i).toNat + ((run x 9 &&& doubled x).testBit i).toNat)) := by
  simp only [mass, span, Nat.testBit_and, doubled_bit hi, read_run hi]
  exact expansion _ _ _ _

theorem mass_sum {w : ℕ} (hw : w ≤ width) (x : Bits) :
    ∑ i ∈ Finset.range w, mass (value x 150 i) = totalMass x w := by
  rw [Finset.sum_congr rfl (fun i hi => row_mass ((Finset.mem_range.mp hi).trans_le hw) x)]
  simp only [totalMass, Nineteen.Columns.short_count _ hw, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range, ← Finset.mul_sum]

end ConductorDescent.Pentagon.Parity
