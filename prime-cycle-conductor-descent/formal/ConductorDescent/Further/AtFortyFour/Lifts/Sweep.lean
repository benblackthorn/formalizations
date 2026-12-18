module

public import ConductorDescent.Further.AtFortyFour.Lifts.Squares

/-!
# Elimination of the paired squares

A certificate row with index zero is an equation in the known
coordinates. A positive index gives an expression for the square
at that index. Such an expression cannot take the value two.
-/

public section

namespace ConductorDescent.FortyFour

namespace Lift

open Pack

/-- Use zero for an equation and the diagonal square at a positive parameter index for a square
test. -/
@[expose]
def headTerm (j : ℕ) : Pack := if j = 0 then Pack.empty else outer (point j) (point j)

/-- A square index, or zero for an equation, paired with multipliers for the 56 quadratic tests. -/
abbrev Pivot := ℕ × Pack

/-- Subtract the given linear combination of the quadratic equations from the form. -/
@[expose]
def reduce (A : ℕ → Pack) (x r : Pack) : Pack := sub x (combineRows A r)

theorem same {A : ℕ → Pack} {v : ℕ → ZMod 3}
    (zero : ∀ i < 56, (Reader.matrix v).val (A i) = 0) (x r : Pack) :
    (Reader.matrix v).val (reduce A x r) = (Reader.matrix v).val x := by
  rw [reduce, Reader.minus, combineRows, combine_zero _ _ _ _ zero, sub_zero]

namespace Grid

/-- Mark violations of a zero equation or a square constraint when the reduced form is usable. -/
@[expose]
def forbid (g : Grid) (d : ℕ) (A : ℕ → Pack) (p : Pivot) : ℕ :=
  let q := reduce A (headTerm p.1) p.2
  if g.inside q ∧ stable d q then
    let x := g.evaluate q
    if p.1 = 0 then x.occupied else x.occupied &&& x.neg
  else 0

theorem allow {d i : ℕ} {A : ℕ → Pack} {v : ℕ → ZMod 3} {g : Grid}
    (zero : ∀ j < 56, (Reader.matrix v).val (A j) = 0)
    (h : g.holds (squash d v) i) (p : Pivot) :
    (g.forbid d A p).testBit i = false := by
  let q := reduce A (headTerm p.1) p.2
  unfold forbid
  dsimp only
  split
  · next ok =>
    have eq := eval_read h ok.1
    rw [invariant ok.2, same zero] at eq
    change (g.evaluate q).read i = _ at eq
    rw [headTerm] at eq
    split
    · next hp =>
      rw [ite_eq_left hp, Reader.zero] at eq
      exact (read_zero _ _).mp eq
    next hp =>
      rw [ite_eq_right hp, eval_outer] at eq
      have nz : (g.evaluate q).read i ≠ -1 := by
        rw [show (g.evaluate q).read i = _ from eq]
        exact (by decide : ∀ x : ZMod 3, x*x ≠ -1) _
      have aux (x : Pack) (okx : x.read i ≠ -1) :
          (x.occupied &&& x.neg).testBit i = false := by
        rw [Pack.occupied, Nat.testBit_and, Nat.testBit_xor]
        unfold Pack.read at okx
        cases hp' : x.pos.testBit i <;> cases hn : x.neg.testBit i <;> try rfl
        rw [hp', hn, show bit false = 0 from rfl, show bit true = 1 from rfl, zero_sub] at okx
        exact absurd rfl okx
      exact aux _ nz
  simp

/-- Combine the rejections from all pivots into one bit set of rows. -/
@[expose]
def mask (g : Grid) (d : ℕ) (A : ℕ → Pack) : List Pivot → ℕ
  | [] => 0
  | p::ps => g.forbid d A p ||| mask g d A ps

theorem not_masked {d i : ℕ} {A : ℕ → Pack} {v : ℕ → ZMod 3} {g : Grid}
    (zero : ∀ j < 56, (Reader.matrix v).val (A j) = 0)
    (h : g.holds (squash d v) i) (ps : List Pivot) :
    (g.mask d A ps).testBit i = false := by
  induction ps with
  | nil => simp [mask]
  | cons p ps ih => rw [mask, Nat.testBit_or, allow zero h, ih, Bool.false_or]

end Grid

/-- A certificate screening ternary coordinates and binary squared deviations for a paired
layout. -/
structure Sweep where
  /-- Number of ternary coordinates following the constant. -/
  d : ℕ
  /-- Number of binary square coordinates to enumerate. -/
  binary : ℕ
  /-- Equations and square constraints used to exclude assignments. -/
  proof : List Pivot
  /-- Indices of the sampled rows retained by the certificate. -/
  keep : List ℕ

namespace Sweep

/-- All combinations of the prescribed ternary and binary coordinates. -/
@[expose]
def sample (s : Sweep) : Grid := Grid.trial s.d s.binary

/-- The sampled assignments selected by the retention list. -/
@[expose]
def output (s : Sweep) : Grid := s.sample.keep s.keep

/-- Check that every sampled assignment is either excluded by a pivot or retained. -/
@[expose]
def check (s : Sweep) (A : ℕ → Pack) : Bool :=
  Grid.covered s.sample.width (s.sample.mask s.d A s.proof) (Grid.marks s.keep)

theorem screen {A : ℕ → Pack} {v : ℕ → ZMod 3} {s : Sweep} (ok : s.check A)
    (h : v 0 = 1) (zero : ∀ i < 56, (Reader.matrix v).val (A i) = 0) :
    ∃ j, s.output.holds (Grid.squash s.d v) j := by
  obtain ⟨i,hi⟩ := Grid.try_all h s.d s.binary
  exact Grid.keep_holds hi (Grid.covered_at ok hi.1 (Grid.not_masked zero hi _))

end Sweep

end Lift

end ConductorDescent.FortyFour
