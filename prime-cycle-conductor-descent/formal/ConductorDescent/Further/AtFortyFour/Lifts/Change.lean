module

public import ConductorDescent.Further.AtFortyFour.Lifts.Equations

/-!
# Checking the elimination of the linear constraints

Compute parameters as linear forms in the site digits and reconstruct
the digits from these parameters. Each reconstruction error must equal
a supplied linear combination of the row, lag and sign equations.
-/

public section

namespace ConductorDescent.FortyFour

namespace Lift

open Pack

/-- A list of ternary coefficient columns, stored as pairs of bit sets. -/
abbrev Table := List Pack

/-- Read a column by its zero-based index, using the zero column beyond the table. -/
@[expose]
def entry (xs : Table) (i : ℕ) : Pack := xs[i]?.getD empty

/-- The coordinate vector of a physical site, with position zero reserved for the constant. -/
@[expose]
def unitBoard (x : Site) : Pack := point (number x + 1)

/-- Put one in coordinate zero and the 44 site digits in coordinates one through 44. -/
@[expose]
def coordinates (h : Board) (i : ℕ) : ZMod 3 := if i = 0 then 1 else h (site (i-1))

theorem unit_values (h : Board) :
    let L := Reader.linear 45 (coordinates h)
    Values L L false unitBoard h := by
  apply Values.linear
  · exact Reader.basis _ (by decide)
  intro x
  have lt := number_lt x
  rw [unitBoard, Reader.basis _ (by omega)]
  simp [coordinates, site_number]

/-- Tables for computing parameters from site digits and certifying reconstruction on solutions. -/
structure Change where
  /-- Forms expressing the nonconstant parameters in the original site coordinates. -/
  forward : Table
  /-- Forms reconstructing each of the 44 site digits from the parameters. -/
  inverse : Table
  /-- Multipliers of the linear equations accounting for each site’s reconstruction error. -/
  proof : Table

namespace Change

/-- The form for parameter `i`, including the constant form at index zero. -/
@[expose]
def take (p : Change) (i : ℕ) : Pack :=
  if i = 0 then point 0 else entry p.forward (i-1)

/-- The reconstruction form for the digit at site `x`. -/
@[expose]
def forms (p : Change) (x : Site) : Pack := entry p.inverse (number x)

/-- Evaluate parameter `i` on the site digits of `h`. -/
@[expose]
def params (p : Change) (h : Board) (i : ℕ) : ZMod 3 :=
  (Reader.linear 45 (coordinates h)).val (p.take i)

theorem param_zero (p : Change) (h : Board) : p.params h 0 = 1 := by
  rw [params, take, ite_eq_left rfl, Reader.basis _ (by decide)]
  rfl

/-- The reconstructed coordinate differs from the original by the given combination of 56 linear
equations. -/
@[expose]
def agrees (p : Change) (k : Bool) (w : Board) (i : ℕ) : Prop :=
  combine (entry p.inverse i) p.take 32 =
    add (point (i+1)) (combine (entry p.proof i) (equation k false false w unitBoard) 56)

instance (p : Change) (k : Bool) (w : Board) (i : ℕ) : Decidable (p.agrees k w i) := by
  unfold agrees
  infer_instance

private theorem independent (k last : Bool) (w : Board) (i : ℕ) :
    equation k last false w unitBoard i = equation k false false w unitBoard i := by
  simp [equation, row, lag, sign, goal, power]

theorem reconstruct (p : Change) {k last : Bool} {w h : Board}
    (proof : ∀ i : Fin 44, p.agrees k w i.val) (eq : Rules k last w h) :
    ∀ x, (Reader.linear 32 (p.params h)).val (p.forms x) = h x := by
  intro x
  let L := Reader.linear 45 (coordinates h)
  have value : Values L L false unitBoard h := unit_values h
  have vanish (i : ℕ) (_ : i < 56) :
      L.val (equation k false false w unitBoard i) = 0 := by
    rw [← independent k last]
    exact value.equation_zero eq _
  have a := proof ⟨number x, number_lt x⟩
  unfold agrees at a
  have e := congrArg L.val a
  rw [L.plus, eval_combine, combine_zero _ _ _ _ vanish, add_zero] at e
  exact e.trans (value.value x)

end Change
end Lift

end ConductorDescent.FortyFour
