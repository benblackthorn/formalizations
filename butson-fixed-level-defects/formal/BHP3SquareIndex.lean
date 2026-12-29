module

public import BHP3SquareInverse

public section

/- NEW to OLD axis map of the printed conjugation. It does not
switch the two five-row bits. Both axes of the second factor use it. -/
namespace BHP3Rect.Square
open Gauss Transport

/-- Double the within-block residue to pass from the seed to its complex conjugate. -/
def mirror : Axis ≃ Axis where
  toFun i := (i.1,2*i.2)
  invFun i := (i.1,3*i.2)
  left_inv i := by
    change (i.1,3*(2*i.2)) = i
    rw [← mul_assoc,show (3 : F)*2 = 1 by decide,one_mul]
  right_inv i := by
    change (i.1,2*(3*i.2)) = i
    rw [← mul_assoc,show (2 : F)*3 = 1 by decide,one_mul]

theorem mirror_cell (i j : Axis) : cell (mirror i) (mirror j) = -cell i j := by
  have h : cell (mirror i) (mirror j) = 4 * cell i j := by
    rcases i with ⟨a,s⟩
    rcases j with ⟨b,t⟩
    change E a b (2*s) (2*t) = 4 * E a b s t
    cases a <;> cases b <;> simp only [E] <;> ring1
  rw [h,show (4 : F) = -1 by decide,neg_one_mul]

/-- A pair of sites indexing the entries of the tensor-square action. -/
abbrev Pair := Site × Site

/-- Regroup the axes after converting the second tensor factor to the conjugate seed. -/
def standard : Pair ≃ Pair where
  toFun p := ((p.1.1,mirror p.2.1),(p.1.2,mirror p.2.2))
  invFun p := ((p.1.1,p.2.1),(mirror.symm p.1.2,mirror.symm p.2.2))
  left_inv p := by
    change ((p.1.1,p.1.2),(mirror.symm (mirror p.2.1),mirror.symm (mirror p.2.2))) = p
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  right_inv p := by
    change ((p.1.1,mirror (mirror.symm p.1.2)),(p.2.1,mirror (mirror.symm p.2.2))) = p
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

/-- Add the two seed exponents to obtain an ordinary tensor-square entry exponent. -/
@[expose] def ordinary (i j : Site) : F := cell i.1 j.1 + cell i.2 j.2

/-- Four-entry exponent appearing in the Berezin matrix of an exponent array. -/
@[expose] def rectangle {I : Type*} (A : I → I → F) (a b : I × I) : F :=
  A a.1 b.2 - A b.1 b.2 + A b.1 a.2 - A a.1 a.2

theorem seed_rectangle (a b : Site) : rectangle cell a b = rect a b := rfl

theorem ordinary_rectangle (a b c e : Site) :
    rectangle ordinary (standard (a,b)) (standard (c,e)) = rect a c - rect b e := by
  change (cell a.1 c.2 + cell (mirror b.1) (mirror e.2)) -
    (cell c.1 c.2 + cell (mirror e.1) (mirror e.2)) +
    (cell c.1 a.2 + cell (mirror e.1) (mirror b.2)) -
    (cell a.1 a.2 + cell (mirror b.1) (mirror b.2)) =
      rectangle cell a c - rectangle cell b e
  simp only [mirror_cell,rectangle]
  ring1

end BHP3Rect.Square
