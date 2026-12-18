module

public import ConductorDescent.Further.AtFortyFour.Lifts.Numbering

/-!
# Reading the row, lag and sign equations as columns

The constant coordinate has index zero. The same construction gives
linear forms of the site variables or quadratic forms after substitution.
-/

public section

namespace ConductorDescent.FortyFour

namespace Lift

open Pack

/-- A ternary linear form at each site, represented by its coefficient column. -/
abbrev Forms := Site → Pack

/-- The row moment minus its target, counting the mark in the size of the zero packet. -/
@[expose]
def row (last sq : Bool) (w : Board) (X : Forms) (b : ZMod 3) : Pack :=
  let n := (if b = 0 then 1 else 0) + amount (fun x => w x = b)
  sub (collect (fun x => if w x = b then term sq (X x) else empty))
    (scale (goal last (power sq) n) (term sq (point 0)))

/-- Subtract the shifted site form and the borrow from the starting site form. -/
@[expose]
def jump (k : Bool) (w : Board) (X : Forms) (t x : Site) : Pack :=
  sub (sub (X x) (X (slide k x t)))
    (scale (borrow (w x) (w (slide k x t))) (point 0))

/-- The moment of the lag packet with first-digit difference one, minus its target. -/
@[expose]
def lag (k last sq : Bool) (w : Board) (X : Forms) (t : Site) : Pack :=
  sub (collect (fun x => if picks k w t x then term sq (jump k w X t x) else empty))
    (scale (goal last (power sq) (amount (picks k w t))) (term sq (point 0)))

/-- The signed moment for the chosen character and digit, or zero when that test is absent. -/
@[expose]
def sign (k last sq : Bool) (w : Board) (X : Forms) (r : I) (b : ZMod 3) : Pack :=
  if Signed.Character k r ∧ (sq = false ∨ last = false) then
    collect (fun x => if w x = b then
      scale (Signed.reduce (Signed.parity r x.1)) (term sq (X x)) else empty)
  else empty

/-- Three row packets, forty-four lags and up to nine sign tests. -/
@[expose]
def equation (k last sq : Bool) (w : Board) (X : Forms) (i : ℕ) : Pack :=
  if i < 3 then row last sq w X i
  else if i < 47 then lag k last sq w X (site (i-3))
  else sign k last sq w X ⟨(i-47)/3%3+1,by omega⟩ ((i-47 : ℕ) : ZMod 3)

variable {k last sq : Bool} {w h : Board} {X : Forms} {L Q : Reader}

/-- Two evaluations recover the site digits, the constant one and the specified powers of linear
forms. -/
structure Values (L Q : Reader) (sq : Bool) (X : Forms) (h : Board) : Prop where
  value : ∀ x, L.val (X x) = h x
  one : L.val (point 0) = 1
  term : ∀ y, Q.val (Lift.term sq y) = (L.val y) ^ power sq

namespace Values

theorem linear (L : Reader) (h₁ : L.val (point 0) = 1)
    (value : ∀ x, L.val (X x) = h x) : Values L L false X h :=
  ⟨value, h₁, fun y => (pow_one (L.val y)).symm⟩

theorem quadratic (v : ℕ → ZMod 3) (h₁ : v 0 = 1)
    (value : ∀ x, (Reader.linear 32 v).val (X x) = h x) :
    Values (Reader.linear 32 v) (Reader.matrix v) true X h :=
  ⟨value, (Reader.basis v (by decide)).trans h₁, fun y => by
    simp [Lift.term, power, eval_outer, pow_two]⟩

theorem row_zero (v : Values L Q sq X h) (eq : Rules k last w h) (b : ZMod 3) :
    Q.val (row last sq w X b) = 0 := by
  rw [row, Q.minus, collect_val, Q.smul, v.term, v.one, one_pow, mul_one, amount_eq]
  simp_rw [apply_ite Q.val, Q.zero, v.term, v.value]
  exact sub_eq_zero.mpr (eq.rows b _ (power_ok sq))

theorem lag_zero (v : Values L Q sq X h) (eq : Rules k last w h) (t : Site) :
    Q.val (lag k last sq w X t) = 0 := by
  have e (x) : L.val (jump k w X t x) = newLag k w h t x := by
    rw [jump, L.minus, L.minus, v.value, v.value, L.smul, v.one, mul_one, newLag]
  rw [lag, Q.minus, collect_val, Q.smul, v.term, v.one, one_pow, mul_one, amount_eq]
  simp_rw [apply_ite Q.val, Q.zero, v.term, e]
  exact sub_eq_zero.mpr (eq.lags t _ (power_ok sq))

theorem sign_zero (v : Values L Q sq X h) (eq : Rules k last w h) (r : I) (b : ZMod 3) :
    Q.val (sign k last sq w X r b) = 0 := by
  unfold sign
  split
  · next e =>
    have d : power sq = 1 ∨ power sq = 2 ∧ last = false := by
      rcases e.2 with he | he
      · exact Or.inl (by rw [he]; rfl)
      cases sq <;> simp [power, he]
    rw [collect_val]
    simpa only [apply_ite Q.val, Q.zero, Q.smul, v.term, v.value, mul_ite, mul_zero]
      using eq.signs r e.1 b _ d
  exact Q.zero

theorem equation_zero (v : Values L Q sq X h) (eq : Rules k last w h) (i : ℕ) :
    Q.val (equation k last sq w X i) = 0 := by
  unfold equation
  split
  · exact v.row_zero eq _
  split
  · exact v.lag_zero eq _
  exact v.sign_zero eq _ _

end Values
end Lift

end ConductorDescent.FortyFour
