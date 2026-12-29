module

public import BHP8OcticGrid
public import BHP7RowCheck

public section

/- Fix the output site i, then one coordinate k of the input (k,l).
   A row covers l = 0,…,5. No list of omitted columns is trusted. -/
namespace Butson.EightMoment.Exact
open Butson.EightGap.Spin.RowCheck

/-- A matrix row and the first of the two column coordinates. -/
abbrev Line := Site × Fin 6

/-- Entry numerator multiplied by the denominator of the comparison matrix. -/
@[expose] def side (A B : Sheet) (p : Line) (l : Fin 6) : Quad :=
  byInt (B.den : ℤ) (A.num p.1 (p.2,l))

/-- All entries of the two matrices agree after clearing denominators. -/
@[expose] def EqualRows (A B : Sheet) : Prop :=
  ∀ p : Line, Prefix (side A B) (side B A) p 6

theorem read_line (z : ℂ) (A B : Sheet) (p : Line)
    (h : Prefix (side A B) (side B A) p 6) (l : Fin 6) :
    unpack z A p.1 (p.2,l) = unpack z B p.1 (p.2,l) := by
  have e := congrArg (ev z) (finish (side A B) (side B A) p h l)
  simp only [side,ev_byInt,Int.cast_natCast] at e
  change ev z (A.num p.1 (p.2,l))/(A.den : ℂ) =
    ev z (B.num p.1 (p.2,l))/(B.den : ℂ)
  apply (div_eq_div_iff (den_ne A) (den_ne B)).mpr
  simpa only [mul_comm] using e

theorem read_rows (z : ℂ) {A B : Sheet} (h : EqualRows A B) :
    unpack z A = unpack z B := by
  apply Matrix.ext
  intro i j
  exact read_line z A B (i,j.1) (h (i,j.1)) j.2

theorem read_multiply {z : ℂ} (h4 : z^4 = -1) (A B C : Sheet)
    (h : EqualRows (product A B) C) :
    unpack z A * unpack z B = unpack z C :=
  (unpack_product h4 A B).symm.trans (read_rows z h)

theorem two_halves (A B : Sheet) (p : Line)
    (first : chunk (side A B) (side B A) p 0 3 = true)
    (last : chunk (side A B) (side B A) p 3 3 = true) :
    Prefix (side A B) (side B A) p 6 :=
  extend (side A B) (side B A) p 3 3
    (extend (side A B) (side B A) p 0 3 (start (side A B) (side B A) p) first) last

end Butson.EightMoment.Exact
