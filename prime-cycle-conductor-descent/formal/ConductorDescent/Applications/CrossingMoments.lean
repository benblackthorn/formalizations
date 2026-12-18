module

public import ConductorDescent.Applications.MotionInventory
public import ConductorDescent.Applications.CrossCorrelation
public import ConductorDescent.Statements.ResidueWords

/-!
# Height levels and their lag sums

When all nonzero displacements have multiplicity divisible by
five, any weight on their values gives a vanishing sum in the
field of five elements. The weight at zero must vanish.
-/

public section

namespace ConductorDescent.Crossings

open Motion

/-- The site divisibilities for one of the two rows. -/
@[expose]
def RowCounts (U : Heights) : Prop :=
  ∀ f : ℤ → ℕ, f 0 = 0 → 5 ∣ ∑ i, f (U i % 0)

/-- The binary word supported on one integer height. -/
@[expose]
def level (U : Heights) (d : ℤ) : ResidueWord := fun i => if U i = d then 1 else 0

variable {U V : Heights}

theorem lag_sum (h : Counts 0 U V) (t : CyclicTime 29) (g : ℤ → ZMod 5) (hg : g 0 = 0) :
    (∑ i, g (difference U t i)) + ∑ i, g (difference V t i) = 0 := by
  have he := h.lags (fun x => (g x).val) (by rw [hg, ZMod.val_zero]) t
  simpa only [Int.emod_zero, Nat.cast_add, Nat.cast_sum, ZMod.natCast_zmod_val] using
    (ZMod.natCast_eq_zero_iff _ 5).mpr he

end ConductorDescent.Crossings
