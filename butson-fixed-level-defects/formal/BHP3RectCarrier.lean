module

public import ButsonQuinticStatements



public section

/- Bits are the consecutive five-row and five-column blocks, with
offsets in ZMod 5. The four E polynomials use the printed row order.
No independent phase choices are made on the four bit-pair blocks. -/
namespace BHP3Rect

export Butson.Quintic (F)
/-- Translation parameters and frequencies on the plane over the field of five elements. -/
abbrev Plane := Butson.Quintic.Index
/-- Block labels recording which half of each axis contains an entry. -/
abbrev Bits := Bool × Bool
/-- Coordinates of a cell in the order-ten seed. -/
abbrev Site := (Bool × F) × (Bool × F)

/-- Fifth-root exponent in each of the four five-by-five blocks. -/
@[expose] def E : Bool → Bool → F → F → F
  | false, false, s, t => s*t
  | false, true, s, t => s*t - s^2
  | true, false, s, t => 3*t^2 - s*t
  | true, true, s, t => 3*s^2 + t^2 + 3*s*t

/-- Alternating sum of exponents in the rectangle determined by two cells. -/
@[expose] def rect (a b : Site) : F :=
  E a.1.1 b.2.1 a.1.2 b.2.2 - E b.1.1 b.2.1 b.1.2 b.2.2 +
  E b.1.1 a.2.1 b.1.2 a.2.2 - E a.1.1 a.2.1 a.1.2 a.2.2

-- Coordinates (X,Y) = (3α+4β,2α+4β), not the original (α,β).
/-- Row displacement induced by a plane translation in the specified half. -/
@[expose] def r : Bool → Plane → F
  | false, v => v.1
  | true, v => v.2 - v.1

/-- Column displacement induced by a plane translation in the specified half. -/
@[expose] def c : Bool → Plane → F
  | false, v => v.2
  | true, v => 2*v.1 + v.2

/-- Site reached from the origin of a given block by the plane displacement. -/
@[expose] def site (A : Bits) (v : Plane) : Site :=
  ((A.1, r A.1 v), (A.2, c A.2 v))

/-- Extract the two block bits from a physical matrix entry. -/
@[expose] def bits (a : Site) : Bits := (a.1.1, a.2.1)

/-- Recover the translation vector from the two within-block indices. -/
@[expose] def unshift : Bool → Bool → F → F → Plane
  | false, false, s, t => (s,t)
  | false, true, s, t => (s,t - 2*s)
  | true, false, s, t => (t - s,t)
  | true, true, s, t => (2*(t - s),2*t - s)

/-- Plane coordinates of an entry relative to its block origin. -/
@[expose] def coord (a : Site) : Plane := unshift a.1.1 a.2.1 a.1.2 a.2.2

theorem bits_site (A : Bits) (v : Plane) : bits (site A v) = A := rfl

theorem five_zero : (5 : F) = 0 := by decide

theorem coord_site (A : Bits) (v : Plane) : coord (site A v) = v := by
  rcases A with ⟨p,q⟩
  rcases v with ⟨x,y⟩
  cases p <;> cases q
  · rfl
  · change (x, 2*x + y - 2*x) = (x,y)
    rw [show 2*x + y - 2*x = y by ring1]
  · change (y - (y - x), y) = (x,y)
    rw [show y - (y - x) = x by ring1]
  · apply Prod.ext
    · change 2*((2*x + y) - (y - x)) = x
      linear_combination x * five_zero
    · change 2*(2*x + y) - (y - x) = y
      linear_combination x * five_zero

theorem site_coord (a : Site) : site (bits a) (coord a) = a := by
  rcases a with ⟨⟨p,s⟩,⟨q,t⟩⟩
  cases p <;> cases q
  · rfl
  · change ((false,s),(true,2*s + (t - 2*s))) = ((false,s),(true,t))
    rw [show 2*s + (t - 2*s) = t by ring1]
  · change ((true,t - (t - s)),(false,t)) = ((true,s),(false,t))
    rw [show t - (t - s) = s by ring1]
  · change ((true,2*t - s - 2*(t - s)),(true,2*(2*(t - s)) + (2*t - s))) =
      ((true,s),(true,t))
    have ht : 2*(2*(t - s)) + (2*t - s) = t := by
      linear_combination (t - s) * five_zero
    rw [show 2*t - s - 2*(t - s) = s by ring1, ht]

/-- Bijection from blocks and translated plane coordinates to physical sites. -/
@[expose] def offsets (x : Plane) : Bits × Plane ≃ Site where
  toFun z := site z.1 (z.2 + x)
  invFun a := (bits a, coord a - x)
  left_inv z := by
    change (bits (site z.1 (z.2 + x)), coord (site z.1 (z.2 + x)) - x) = z
    rw [bits_site, coord_site, add_sub_cancel_right]
  right_inv a := by
    change site (bits a) (coord a - x + x) = a
    rw [sub_add_cancel, site_coord]

/-- Translate a site along the plane action, keeping both block bits fixed. -/
@[expose] def move (x : Plane) (a : Site) : Site :=
  ((a.1.1,a.1.2 + r a.1.1 x),(a.2.1,a.2.2 + c a.2.1 x))

private theorem r_add (p : Bool) (x y : Plane) : r p (x+y) = r p x + r p y := by
  change r p (x.1 + y.1, x.2 + y.2) = _
  cases p <;> simp only [r]; ring1

private theorem c_add (q : Bool) (x y : Plane) : c q (x+y) = c q x + c q y := by
  change c q (x.1 + y.1, x.2 + y.2) = _
  cases q <;> simp only [c]; ring1

theorem move_site (A : Bits) (y x : Plane) : move x (site A y) = site A (y+x) := by
  simp only [move, site, r_add, c_add]

theorem coord_move (a : Site) (x : Plane) : coord (move x a) = coord a + x := by
  have h := move_site (bits a) (coord a) x
  rw [site_coord] at h
  rw [h, coord_site]

/-- Row contribution to the change in the exponent under translation by a plane vector. -/
private def leftShift : Bool → Plane → F → F
  | false, x, s => x.1*x.2 + x.2*s
  | true, x, s => x.1*x.2 - x.2*s + 2*x.2^2

/-- Column contribution to the change in the exponent under translation by a plane vector. -/
private def rightShift : Bool → Plane → F → F
  | false, x, t => x.1*t
  | true, x, t => x.1*t + x.1^2

private theorem shift_E (p q : Bool) (s t : F) (x : Plane) :
    E p q (s + r p x) (t + c q x) =
      E p q s t + leftShift p x s + rightShift q x t := by
  cases p <;> cases q <;> simp only [E, leftShift, rightShift, r, c]
  · ring1
  · ring1
  · linear_combination (x.2*t) * five_zero
  · linear_combination (x.2*(2*s + t + x.2)) * five_zero

theorem rect_move (a b : Site) (x : Plane) : rect (move x a) (move x b) = rect a b := by
  simp only [rect, move, shift_E]
  ring1

-- The homogeneous quadratic at the block origin, with the literal signs.
/-- Indicator of the first half, valued in the field of five elements. -/
@[expose] def eps (p : Bool) : F := if p then 0 else 1
/-- Row-dependent multiplier of the first square term in the rectangle exponent. -/
@[expose] def U (p : Bool) : F := if p then 2 else 1
/-- Column-dependent multiplier of the second square term in the rectangle exponent. -/
@[expose] def V (q : Bool) : F := if q then -1 else 2
/-- Signed multiplier for the mixed term of the block quadratic form. -/
@[expose] def w (p q : Bool) : F := if p then (if q then -2 else -1) else 1

/-- Quadratic rectangle exponent as a function of the plane displacement. -/
@[expose] def quad (A B : Bits) (y : Plane) : F :=
  U B.1 * (eps A.2 - eps B.2) * (r B.1 y)^2 -
  w B.1 B.2 * r B.1 y * c B.2 y +
  V B.2 * (eps A.1 - eps B.1) * (c B.2 y)^2

private theorem split_E (p q : Bool) (s t : F) :
    E p q s t = U p * eps q * s^2 + w p q * s*t + V q * eps p * t^2 -
      U p * s^2 - V q * t^2 := by
  cases p <;> cases q
  · change s*t = 1*1*s^2 + 1*s*t + 2*1*t^2 - 1*s^2 - 2*t^2
    ring1
  · change s*t - s^2 = 1*0*s^2 + 1*s*t + (-1)*1*t^2 - 1*s^2 - (-1)*t^2
    ring1
  · change 3*t^2 - s*t = 2*1*s^2 + (-1)*s*t + 2*0*t^2 - 2*s^2 - 2*t^2
    linear_combination (t^2) * five_zero
  · change 3*s^2 + t^2 + 3*s*t = 2*0*s^2 + (-2)*s*t + (-1)*0*t^2 - 2*s^2 - (-1)*t^2
    linear_combination (s^2 + s*t) * five_zero

private theorem r_zero (p : Bool) : r p 0 = 0 := by
  cases p
  · rfl
  · exact sub_self (0 : F)

private theorem c_zero (q : Bool) : c q 0 = 0 := by
  cases q
  · rfl
  · change (2 : F) * 0 + 0 = 0
    rw [mul_zero, zero_add]

theorem center (A B : Bits) (x y : Plane) :
    rect (site A x) (site B (y+x)) = quad A B y := by
  have h := rect_move (site A 0) (site B y) x
  rw [move_site, move_site, zero_add] at h
  rw [h]
  simp only [rect, site, r_zero, c_zero, split_E, quad]
  ring1

end BHP3Rect
