module

public import BHP12ExceptionalLetter
import Mathlib.Algebra.Group.Fin.Basic

public section

/- Clock labels for the positive D-free recurrence only. The parameter is
   w = u⁻¹; w = 2 is the unit-3 letter and w = 3 is the unit-2 letter. -/
namespace Butson.DirectionLaw.Exceptional.Clock

/-- Recover the twisting unit from its inverse label by exchanging two and three. -/
@[expose] def unitOf (w : F) : F := if w = 2 then 3 else if w = 3 then 2 else w
/-- Additive inverse of a quintic clock displacement. -/
@[expose] def neg (w : F) : F := 0 - w

theorem scales : ∀ w : F, w ≠ 0 → ∀ x : F,
    unitOf w * (w*x) = x ∧ w * (unitOf w*x) = x := by decide

/- Both uses (colour and pi0) are involutions. -/
/-- Update a mode using an involutive block family and an inverse-unit clock step. -/
@[expose] def act (π : F → F → F) (w : F) : Slot → Slot
  | (t,l,h,d) =>
    let s := π l (π l t - w*d)
    let k := l - w*h
    (s,k,h,unitOf w * (π k t - π k s))

/-- Return to the original coordinates by moving the exceptional fibre from zero to one. -/
def oldSlot (x : Slot) : Slot := (x.1,x.2.1+1,x.2.2.1,x.2.2.2)
/-- Shift the fibre coordinate so that its exceptional value becomes zero. -/
def newSlot (x : Slot) : Slot := (x.1,x.2.1-1,x.2.2.1,x.2.2.2)
/-- Original transposition family after shifting the exceptional fibre to zero. -/
def pi0 (l t : F) : F := colour (l+1) t

theorem pi0_invol (l t : F) : pi0 l (pi0 l t) = t := invol (l+1) t

theorem shifts (x : Slot) : oldSlot (newSlot x) = x ∧ newSlot (oldSlot x) = x := by
  have a : ∀ l : F, l-1+1 = l := by decide
  have b : ∀ l : F, l+1-1 = l := by decide
  obtain ⟨t,l,h,d⟩ := x
  constructor <;> simp only [oldSlot, newSlot, a, b]

theorem original (x : Slot) : act colour 1 x = T x := by
  have a : ∀ d : F, 1*d = d := by decide
  have b : unitOf 1 = 1 := rfl
  obtain ⟨t,l,h,d⟩ := x
  simp only [act, T, seek, a, b]

theorem move (w : F) (x : Slot) :
    act colour w (oldSlot x) = oldSlot (act pi0 w x) := by
  have a : ∀ l b : F, l+1-b = (l-b)+1 := by decide
  obtain ⟨t,l,h,d⟩ := x
  simp only [act, oldSlot, pi0, a]

private theorem pi0_plain : ∀ l : F, l ≠ 0 → ∀ t : F, pi0 l t = t := by decide
theorem nneg : ∀ w : F, w ≠ 0 → neg w ≠ 0 := by decide
private theorem prod : ∀ x y : F, x ≠ 0 → y ≠ 0 → x*y ≠ 0 := by decide
private theorem undiff : ∀ x y : F, x + (y-x) = y := by decide
private theorem subleft : ∀ x y : F, x+y-x = y := by decide

/-- Scaled difference of the exceptional permutation at two sites separated by `wd`. -/
@[expose] def C (a w d : F) : F := unitOf w * (colour 1 (a+w*d) - colour 1 a)
/-- Recover the displacement parameter from a scaled difference through the involution. -/
@[expose] def Ci (a w d : F) : F := unitOf w * (colour 1 (colour 1 a + w*d) - a)

theorem slopes (a w d : F) (hw : w ≠ 0) :
    C a w (Ci a w d) = d ∧ Ci a w (C a w d) = d := by
  have hleft (x : F) := (scales w hw x).1
  have hright (x : F) := (scales w hw x).2
  constructor <;> simp only [C, Ci, hleft, hright, undiff, subleft, invol]

/-- Convert a difference on arrival at the exceptional fibre to the unit-step convention. -/
@[expose] def E (a w d : F) : F := Ci a 1 (C a w d)
/-- Convert a unit-step difference on departure to the opposite-step convention. -/
@[expose] def depart (a w d : F) : F := Ci a (neg w) (C a 1 d)

theorem inverse_labels (a w d : F) (hw : w ≠ 0) :
    E a (neg w) (depart a w d) = d ∧ depart a w (E a (neg w) d) = d := by
  unfold E depart
  constructor
  · rw [(slopes a _ _ (nneg w hw)).1, (slopes a 1 _ (by decide)).2]
  · rw [(slopes a 1 _ (by decide)).1, (slopes a _ _ (nneg w hw)).2]

theorem zero_fixed : ∀ a w : F, E a w 0 = 0 ∧ depart a w 0 = 0 := by decide

theorem neg_twice : ∀ d : F, neg (neg d) = d := by decide

theorem four_slopes (a w d : F) (hw : w ≠ 0) (hd : d ≠ 0) :
    E a w d ≠ 0 ∧ depart a w d ≠ 0 := by
  constructor
  · intro he
    have heq := (inverse_labels a (neg w) d (nneg w hw)).2
    rw [neg_twice, he, (zero_fixed a (neg w)).2] at heq
    exact hd heq.symm
  · intro he
    have heq := (inverse_labels a w d hw).1
    rw [he, (zero_fixed a (neg w)).1] at heq
    exact hd heq.symm

/- At j = 0 the physical fourth coordinate is σₐ d, σₐ = Cₐ,₁.
   Everywhere else the fourth coordinate is d. -/
/-- Mode with intercept `a`, clock index `j` and the exceptional frequency correction at zero. -/
@[expose] def place (a j h d : F) : Slot := (a+j*d,j*h,h,if j = 0 then C a 1 d else d)

private theorem atZero (a h d : F) : place a 0 h d = (a,0,h,C a 1 d) := by
  have z : ∀ x : F, 0*x = 0 := by decide
  have r : ∀ x : F, x+0 = x := by decide
  simp only [place, z, r, ite_true]

private theorem off (a j h d : F) (hj : j ≠ 0) :
    place a j h d = (a+j*d,j*h,h,d) := by simp only [place, ite_eq_right hj]

theorem arrival (a w h d : F) (hw : w ≠ 0) (hh : h ≠ 0) :
    act pi0 w (place a w h d) = place a 0 h (E a w d) := by
  have z : ∀ x : F, x-x = 0 := by decide
  rw [off _ _ _ _ hw, atZero, E, (slopes a 1 _ (by decide)).1]
  simp only [act, pi0_plain _ (prod w h hw hh), add_sub_cancel_right, z, C]
  rfl

private theorem ci_add (a w d : F) (hw : w ≠ 0) :
    a + w * Ci a w d = colour 1 (colour 1 a + w*d) := by
  unfold Ci
  rw [(scales _ hw _).2, undiff]

theorem departure (a w h d : F) (hw : w ≠ 0) (hh : h ≠ 0) :
    act pi0 w (place a 0 h d) = place a (neg w) h (depart a w d) := by
  have m := nneg w hw
  have hk : 0 - w*h ≠ 0 := nneg _ (prod w h hw hh)
  have shift : ∀ x y : F, neg x * y = 0 - x*y := by decide
  have minus : ∀ x y : F, x + (0-y) = x-y := by decide
  have flip : ∀ x y z : F, unitOf (neg x) * (y-z) = unitOf x * (z-y) := by decide
  rw [atZero, off _ _ _ _ m, depart, ci_add a _ _ m]
  simp only [act, Ci, pi0_plain _ hk, shift, minus, flip]
  rfl

theorem ordinary (a j w h d : F) (hw : w ≠ 0) (hh : h ≠ 0)
    (hj : j ≠ 0) (hk : j-w ≠ 0) :
    act pi0 w (place a j h d) = place a (j-w) h d := by
  have dist : ∀ x y z : F, (x-y)*z = x*z-y*z := by decide
  have tail : ∀ x y z : F, x+(y-z) = x+y-z := by decide
  have undo : ∀ x y : F, x-(x-y) = y := by decide
  have nxt : j*h-w*h ≠ 0 := by rw [← dist]; exact prod _ _ hk hh
  rw [off _ _ _ _ hj, off _ _ _ _ hk]
  simp only [act, pi0_plain _ (prod j h hj hh), pi0_plain _ nxt, undo,
    (scales w hw d).1, dist, tail]

/- Read each row at actual slopes d = 1,2,3,4. All maps fix zero.
   A = (3 4)(2 4), B = (3 4)(1 3), compositions right to left. -/
/-- Map the four nonzero frequencies to the listed images while fixing zero. -/
@[expose] def row (x₁ x₂ x₃ x₄ d : F) : F :=
  if d = 1 then x₁ else if d = 2 then x₂ else if d = 3 then x₃
  else if d = 4 then x₄ else 0

theorem at_one : ∀ d : F, E 2 1 d = d ∧ E 3 1 d = d ∧
    depart 2 1 d = row 2 1 4 3 d ∧ depart 3 1 d = d := by decide

theorem at_neg_one : ∀ d : F, E 2 4 d = row 2 1 4 3 d ∧ E 3 4 d = d ∧
    depart 2 4 d = d ∧ depart 3 4 d = d := by decide

theorem at_two : ∀ d : F, E 2 2 d = row 1 3 4 2 d ∧ E 3 2 d = row 4 3 2 1 d ∧
    depart 2 2 d = row 3 2 4 1 d ∧ depart 3 2 d = row 4 3 2 1 d := by decide

theorem at_neg_two : ∀ d : F, E 2 3 d = row 4 2 1 3 d ∧ E 3 3 d = row 4 3 2 1 d ∧
    depart 2 3 d = row 1 4 2 3 d ∧ depart 3 3 d = row 4 3 2 1 d := by decide

theorem copy_zero : ∀ w d : F, 2 * E 0 w d = E 2 w (2*d) ∧
    2 * depart 0 w d = depart 2 w (2*d) := by decide

theorem copy_one : ∀ w d : F, neg (E 1 w d) = E 0 w (neg d) ∧
    neg (depart 1 w d) = depart 0 w (neg d) := by decide

theorem copy_four : ∀ w d : F, neg (E 4 w d) = E 2 w (neg d) ∧
    neg (depart 4 w d) = depart 2 w (neg d) := by decide

end Butson.DirectionLaw.Exceptional.Clock
