module

public import ConductorDescent.Further.AtFortyFour.Lifts.Quadratic

/-!
# Certifying the surviving prefixes
-/

public section

namespace ConductorDescent.FortyFour

namespace Lift

open Pack

/-- Each entry in the table gives multipliers for one consequence of
the system of quadratic equations. -/
@[expose]
def combineRows (A : ℕ → Pack) (c : Pack) : Pack := combine c A 56

namespace Grid

/-- Mark assignments that violate at least one testable combination of the quadratic equations. -/
@[expose]
def failures (g : Grid) (A : ℕ → Pack) : Table → ℕ
  | [] => 0
  | r::rs => g.rejects (combineRows A r) ||| failures g A rs

/-- Each of the first `w` rows is either rejected or listed for retention, possibly both. -/
@[expose]
def covered (w failures pass : ℕ) : Bool :=
  let all := 2^w - 1
  (failures ||| pass) &&& all == all

theorem covered_at {w fail pass i : ℕ} (h : covered w fail pass) (hi : i < w)
    (ok : fail.testBit i = false) : pass.testBit i = true := by
  have eq := congrArg (fun x : ℕ => x.testBit i) (beq_iff_eq.mp h)
  simpa only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, ok, Bool.false_or, Bool.and_true] using eq

theorem no_failure {g : Grid} {v : ℕ → ZMod 3} {i : ℕ} {A : ℕ → Pack}
    (live : g.holds v i) (zero : ∀ j < 56, (Reader.matrix v).val (A j) = 0)
    (rows : Table) : (g.failures A rows).testBit i = false := by
  induction rows with
  | nil => simp [failures]
  | cons r rs ih =>
    have eq : (Reader.matrix v).val (combineRows A r) = 0 :=
      combine_zero _ _ _ _ zero
    rw [failures, Nat.testBit_or, clear live eq, ih, Bool.false_or]

end Grid

/-- Appending variables gives a new grid. Test it before compressing it. -/
structure Step where
  /-- Number of new ternary coordinates to assign before testing. -/
  extra : ℕ
  /-- Coefficient vectors of the quadratic consequences used to reject rows. -/
  proof : Table
  /-- Indices of rows retained after the extension. -/
  keep : List ℕ

namespace Step

/-- Extend by the new ternary variables and retain the selected rows. -/
@[expose]
def output (s : Step) (g : Grid) : Grid := (g.extend s.extra).keep s.keep

/-- Check that every extended row is covered by a rejection or by the retention list. -/
@[expose]
def check (s : Step) (A : ℕ → Pack) (g : Grid) : Bool :=
  let t := g.extend s.extra
  Grid.covered t.width (t.failures A s.proof) (Grid.marks s.keep)

theorem advance {g : Grid} {v : ℕ → ZMod 3} {A : ℕ → Pack} {s : Step}
    (h : s.check A g) (zero : ∀ j < 56, (Reader.matrix v).val (A j) = 0)
    (live : ∃ i, g.holds v i) : ∃ j, (s.output g).holds v j := by
  obtain ⟨i,hi⟩ := live
  obtain ⟨j,hj⟩ := Grid.extend_holds hi s.extra
  exact Grid.keep_holds hj (Grid.covered_at h hj.1 (Grid.no_failure hj zero _))

end Step

/-- The quadratic row, lag and sign equations after substitution of the site reconstruction
forms. -/
@[expose]
def squares (p : Change) (k last : Bool) (w : Board) : ℕ → Pack :=
  equation k last true w p.forms

theorem satisfies {k last : Bool} {w h : Board} (p : Change)
    (proof : ∀ i : Fin 44, p.agrees k w i.val) (eq : Rules k last w h) :
    ∀ j < 56, (Reader.matrix (p.params h)).val (squares p k last w j) = 0 := by
  have v := Values.quadratic _ (p.param_zero h) (p.reconstruct proof eq)
  exact fun j _ => v.equation_zero eq j

end Lift

end ConductorDescent.FortyFour
