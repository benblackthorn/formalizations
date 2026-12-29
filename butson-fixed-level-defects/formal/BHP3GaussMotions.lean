module

public import BHP3GaussCentered


public section

/- Printed positions i=(bit,offset). x reflects inside both blocks.
y crosses the two axes. d is the separate multiplier, NOT a member
assumed to commute with both letters. -/
namespace BHP3Rect.Transport
open BHP3Rect.Gauss

private theorem left_two (s : F) : 3*(2*s) = s := by
  linear_combination s * five_zero

private theorem right_two (s : F) : 2*(3*s) = s := by
  linear_combination s * five_zero

/-- Negate the residue while keeping the block bit. -/
@[expose] def reflect : Axis ≃ Axis where
  toFun i := (i.1,-i.2)
  invFun i := (i.1,-i.2)
  left_inv i := by change (i.1,-(-i.2)) = i; rw [neg_neg]
  right_inv i := by change (i.1,-(-i.2)) = i; rw [neg_neg]

/-- Exchange the two blocks while scaling each residue according to its source block. -/
@[expose] def multiplier : Axis ≃ Axis where
  toFun i := (Bool.not i.1, if i.1 then -i.2 else 2*i.2)
  invFun i := (Bool.not i.1, if i.1 then 3*i.2 else -i.2)
  left_inv := by
    rintro ⟨p,s⟩
    cases p
    · change (false,3*(2*s)) = (false,s)
      rw [left_two]
    · change (true,-(-s)) = (true,s)
      rw [neg_neg]
  right_inv := by
    rintro ⟨p,s⟩
    cases p
    · change (false,-(-s)) = (false,s)
      rw [neg_neg]
    · change (true,2*(3*s)) = (true,s)
      rw [right_two]

/-- Affine column-to-row map for the axis-exchanging permutation. -/
@[expose] def fromCol : Axis ≃ Axis where
  toFun j := (Bool.not j.1, if j.1 then j.2+2 else 2*j.2)
  invFun i := (Bool.not i.1, if i.1 then 3*i.2 else i.2-2)
  left_inv := by
    rintro ⟨q,t⟩
    cases q
    · change (false,3*(2*t)) = (false,t)
      rw [left_two]
    · change (true,t+2-2) = (true,t)
      rw [add_sub_cancel_right]
  right_inv := by
    rintro ⟨p,s⟩
    cases p
    · change (false,s-2+2) = (false,s)
      rw [sub_add_cancel]
    · change (true,2*(3*s)) = (true,s)
      rw [right_two]

/-- Affine row-to-column map for the axis-exchanging permutation. -/
@[expose] def fromRow : Axis ≃ Axis where
  toFun i := (Bool.not i.1, if i.1 then 3*i.2+2 else i.2+1)
  invFun j := (Bool.not j.1, if j.1 then j.2-1 else 2*(j.2-2))
  left_inv := by
    rintro ⟨p,s⟩
    cases p
    · change (false,s+1-1) = (false,s)
      rw [add_sub_cancel_right]
    · change (true,2*(3*s+2-2)) = (true,s)
      rw [add_sub_cancel_right, right_two]
  right_inv := by
    rintro ⟨q,t⟩
    cases q
    · change (false,3*(2*(t-2))+2) = (false,t)
      rw [left_two, sub_add_cancel]
    · change (true,t-1+1) = (true,t)
      rw [sub_add_cancel]

/-- Apply one permutation to both the row and column indices. -/
@[expose] def same (A : Axis ≃ Axis) : Site ≃ Site where
  toFun a := (A a.1,A a.2)
  invFun a := (A.symm a.1,A.symm a.2)
  left_inv a := Prod.ext (A.symm_apply_apply a.1) (A.symm_apply_apply a.2)
  right_inv a := Prod.ext (A.apply_symm_apply a.1) (A.apply_symm_apply a.2)

/-- Simultaneous reflection of the two residue coordinates. -/
@[expose] def x : Site ≃ Site := same reflect

/-- Interchange the axes via the affine column-to-row and row-to-column maps. -/
@[expose] def y : Site ≃ Site where
  toFun a := (fromCol a.2,fromRow a.1)
  invFun a := (fromRow.symm a.2,fromCol.symm a.1)
  left_inv a := Prod.ext (fromRow.symm_apply_apply a.1) (fromCol.symm_apply_apply a.2)
  right_inv a := Prod.ext (fromCol.apply_symm_apply a.1) (fromRow.apply_symm_apply a.2)

/-- Simultaneous block exchange and residue scaling on both axes. -/
@[expose] def d : Site ≃ Site := same multiplier

/-- Fifth-root exponent at the given row and column of the seed. -/
@[expose] def cell (i j : Axis) : F := E i.1 j.1 i.2 j.2

private theorem x_cell (i j : Axis) : cell (reflect i) (reflect j) = cell i j := by
  rcases i with ⟨p,s⟩
  rcases j with ⟨q,t⟩
  cases p <;> cases q <;> simp [cell,reflect,E]

/-- Row contribution to the phase change under exchange of the two axes. -/
private def ar (i : Axis) : F :=
  if i.1 then 2*i.2^2 + i.2 + 2 else i.2^2 + 2*i.2 + 1

/-- Column contribution to the phase change under exchange of the two axes. -/
private def ac (j : Axis) : F :=
  if j.1 then -j.2^2 + 2*j.2 + 2 else 2*j.2^2 + j.2

private theorem y_cell (i j : Axis) :
    cell (fromCol j) (fromRow i) = cell i j + ar i + ac j := by
  rcases i with ⟨p,s⟩
  rcases j with ⟨q,t⟩
  cases p <;> cases q <;> simp [cell,fromCol,fromRow,E,ar,ac]
  · linear_combination (2*t^2 + s*t + t) * five_zero
  · linear_combination -(t+1) * five_zero
  · linear_combination (5*s^2+7*s+2-s*t-t-t^2) * five_zero
  · linear_combination (s-s^2) * five_zero

/-- Row correction to the doubled phase after applying the multiplier. -/
private def dr (i : Axis) : F := (if i.1 then 4 else 2) * i.2^2
/-- Column correction to the doubled phase after applying the multiplier. -/
private def dc (j : Axis) : F := (if j.1 then 3 else 4) * j.2^2

private theorem d_cell (i j : Axis) :
    cell (multiplier i) (multiplier j) = 2 * cell i j + dr i + dc j := by
  rcases i with ⟨p,s⟩
  rcases j with ⟨q,t⟩
  cases p <;> cases q <;> simp [cell,multiplier,E,dr,dc]
  · linear_combination (2*s^2+2*s*t) * five_zero
  · ring1
  · linear_combination -(s^2+2*t^2) * five_zero
  · linear_combination -(2*s^2+t^2+s*t) * five_zero

theorem x_rect (a b : Site) : rect (x a) (x b) = rect a b := by
  change cell (reflect a.1) (reflect b.2) - cell (reflect b.1) (reflect b.2) +
    cell (reflect b.1) (reflect a.2) - cell (reflect a.1) (reflect a.2) =
      cell a.1 b.2 - cell b.1 b.2 + cell b.1 a.2 - cell a.1 a.2
  simp only [x_cell]

theorem y_rect (a b : Site) : rect (y a) (y b) = rect a b := by
  change cell (fromCol a.2) (fromRow b.1) - cell (fromCol b.2) (fromRow b.1) +
    cell (fromCol b.2) (fromRow a.1) - cell (fromCol a.2) (fromRow a.1) =
      cell a.1 b.2 - cell b.1 b.2 + cell b.1 a.2 - cell a.1 a.2
  simp only [y_cell]
  ring1

theorem d_rect (a b : Site) : rect (d a) (d b) = 2 * rect a b := by
  change cell (multiplier a.1) (multiplier b.2) - cell (multiplier b.1) (multiplier b.2) +
    cell (multiplier b.1) (multiplier a.2) - cell (multiplier a.1) (multiplier a.2) =
      2 * (cell a.1 b.2 - cell b.1 b.2 + cell b.1 a.2 - cell a.1 a.2)
  simp only [d_cell]
  ring1

end BHP3Rect.Transport
