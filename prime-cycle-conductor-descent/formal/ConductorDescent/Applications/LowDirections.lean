module

public import ConductorDescent.Applications.LowBins

/-!
# Detecting visible digit directions

Search the nine tested lags for any nonzero residue in one of
the two opposite bins. A hit suffices for the visibility condition.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

open OddCatalog Nineteen.Columns SignedKeys

/-- All rows whose first n tests succeed. -/
@[expose]
def every (f : ℕ → ℕ) (n : ℕ) := flip (Plane.anyBit (fun j => flip (f j)) n)

/-- Rows with some visible transition at one of the tested lags. -/
@[expose]
def visible (b : Bank) (a c : ℕ) :=
  Plane.anyBit (fun j => flip (hit b a (j+1) 0 &&& hit b c (j+1) 0)) 9

variable {b : Bank} {i n : ℕ}

theorem every_bit {f : ℕ → ℕ} (hi : i < width) :
    (every f n).testBit i = true ↔ ∀ j < n, (f j).testBit i = true := by
  rw [every, flip_bit hi, Bool.not_eq_true', ← Bool.not_eq_true, Plane.anyBit_iff]
  simp only [flip_bit hi, Bool.not_eq_true', not_exists, not_and, Bool.not_eq_false]

theorem visible_ok (h : Valid b i) (a c : ℕ) (hv : (visible b a c).testBit i = true) :
    Visible (row b i) a c := by
  rw [visible, Plane.anyBit_iff] at hv
  obtain ⟨j, hj, ht⟩ := hv
  have hn : (↑(j+1) : ZMod 19) ≠ 0 := by
    intro he
    have hz := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hz
    omega
  refine ⟨_, hn, ?_⟩
  by_contra! he
  rw [flip_bit h.1, Nat.testBit_and, Bool.not_eq_true'] at ht
  have h₁ := (hit_bit h a (j+1) (by decide : 0 < 5)).mpr (by
    rw [Nat.cast_zero]
    exact he.1)
  have h₂ := (hit_bit h c (j+1) (by decide : 0 < 5)).mpr (by
    rw [Nat.cast_zero]
    exact he.2)
  rw [h₁, h₂] at ht
  contradiction

end ConductorDescent.Nineteen.Low.Check
