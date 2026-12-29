module

public import BHT10PrimeProfile
public import BHT10PrimeTotal
public import Mathlib.Data.Rat.Cast.CharZero

public section

/- A submodule of rational matrices, not the real space regarded over ℚ. -/
noncomputable section

namespace BHT10.Rational

open Fourier

/-- Rational velocity matrices indexed by the two blocks of prime residues. -/
abbrev Board (p : ℕ) := Matrix (Axis p) (Axis p) ℚ

/-- Include a rational velocity matrix in the real coordinate space. -/
@[expose] def liftBoard {p : ℕ} (X : Board p) : Grid p := Matrix.of fun i j => (X i j : ℝ)

variable {p : ℕ} [Fact p.Prime]

/-- Rational velocity matrices whose real images satisfy all tangent equations. -/
@[expose] def physical (p : ℕ) [Fact p.Prime] : Submodule ℚ (Board p) where
  carrier := {X | liftBoard X ∈ full p}
  zero_mem' := by
    have e : liftBoard (0 : Board p) = 0 := by
      apply Matrix.ext
      intro i j
      simp [liftBoard]
    change liftBoard (0 : Board p) ∈ full p
    rw [e]
    exact (full p).zero_mem
  add_mem' := by
    intro X Y hx hy
    have e : liftBoard (X+Y) = liftBoard X + liftBoard Y := by
      apply Matrix.ext
      intro i j
      simp [liftBoard]
    change liftBoard (X+Y) ∈ full p
    rw [e]
    exact (full p).add_mem hx hy
  smul_mem' := by
    intro q X hx
    have e : liftBoard (q • X) = (q : ℝ) • liftBoard X := by
      apply Matrix.ext
      intro i j
      simp [liftBoard, smul_eq_mul]
    change liftBoard (q • X) ∈ full p
    rw [e]
    exact (full p).smul_mem (q : ℝ) hx

/-- Sum the two rational column blocks in the selected Fourier order. -/
@[expose] def plusQ (X : Board p) (s : Bool) : SheetQ p :=
  fun a j => X (s,a) (false,key s j) + X (s,a) (true,key s j)

/-- Subtract the second rational column block from the first in physical order. -/
@[expose] def minusQ (X : Board p) (s : Bool) : SheetQ p :=
  fun a j => X (s,a) (false,j) - X (s,a) (true,j)

/-- Every rational entry is the sum of a row effect and a column effect. -/
@[expose] def stripQ {p : ℕ} (P : SheetQ p) : Prop :=
  ∀ a j, P a j = P a 0 + (P 0 j - P 0 0)

theorem strip_raise (P : SheetQ p) : strip (raiseSheet P) ↔ stripQ P := by
  constructor
  · intro h a j
    apply (Rat.cast_injective (α := ℝ))
    simpa only [raiseSheet, Rat.cast_add, Rat.cast_sub] using h a j
  · intro h a j
    change (P a j : ℝ) = (P a 0 : ℝ) + ((P 0 j : ℝ) - (P 0 0 : ℝ))
    rw [h a j, Rat.cast_add, Rat.cast_sub]

theorem physical_iff (X : Board p) :
    X ∈ physical p ↔ (∀ s, stripQ (plusQ X s)) ∧ ready (minusQ X false) (minusQ X true) := by
  have ea (s : Bool) : sums (liftBoard X) s = raiseSheet (plusQ X s) := by
    funext a j
    simp [sums, liftBoard, raiseSheet, plusQ]
  have eb : differences (liftBoard X) =
      (raiseSheet (minusQ X false), raiseSheet (minusQ X true)) := by
    apply Prod.ext <;> funext a j <;> simp [differences, liftBoard, raiseSheet, minusQ]
  change tangent (liftBoard X) ↔ _
  rw [tangent_split, eb, compare]
  simp only [ea, strip_raise]; rfl

end BHT10.Rational
