module

public import BHP3RectCarrier


public section

/- The only finite certificates are small changes of basis over ZMod 5.
Both orders of each off-diagonal block are checked against quad itself. -/
namespace BHP3Rect.Gauss

/-- Two ordered plane vectors used as columns of a change of coordinates. -/
structure Frame where
  /-- First column of the plane transformation. -/
  p : Plane
  /-- Second column of the plane transformation. -/
  q : Plane

/-- Linear combination of the two columns with the input plane coordinates. -/
@[expose] def through (M : Frame) (x : Plane) : Plane :=
  (M.p.1*x.1 + M.q.1*x.2, M.p.2*x.1 + M.q.2*x.2)

/-- Oriented determinant of the two columns. -/
def D (M : Frame) : F := M.p.1*M.q.2 - M.q.1*M.p.2
/-- Cube of the determinant, its inverse when nonzero over the field of five elements. -/
def revD (M : Frame) : F := (D M)^3

/-- Recover the two coordinates in the chosen basis by the inverse determinant formula. -/
private def back (M : Frame) (y : Plane) : Plane :=
  (revD M * (M.q.2*y.1 - M.q.1*y.2), revD M * (M.p.1*y.2 - M.p.2*y.1))

private theorem undo_through (M : Frame) (h : revD M * D M = 1) (x : Plane) :
    back M (through M x) = x := by
  unfold D at h
  apply Prod.ext <;> simp only [back, through]
  · linear_combination x.1 * h
  · linear_combination x.2 * h

private theorem through_undo (M : Frame) (h : revD M * D M = 1) (y : Plane) :
    through M (back M y) = y := by
  unfold D at h
  apply Prod.ext <;> simp only [back, through]
  · linear_combination y.1 * h
  · linear_combination y.2 * h

/-- Opposite corners of the bit square differ in both coordinates. -/
@[expose] def opposite (A B : Bits) : Bool := decide (A.1 ≠ B.1 ∧ A.2 ≠ B.2)
/-- Second quadratic coefficient after changing coordinates, two at opposite corners. -/
@[expose] def weight (A B : Bits) : F := if opposite A B then 2 else 1
/-- Reciprocal of the second quadratic coefficient modulo five. -/
@[expose] def other (A B : Bits) : F := if opposite A B then 3 else 1

theorem weight_inv (A B : Bits) : weight A B * other A B = 1 := by
  unfold weight other
  cases opposite A B <;> decide

/-- Change of variables diagonalizing the quadratic form for each pair of bit labels. -/
@[expose] def basis : Bits → Bits → Frame
  | (false,false), (false,false) => ⟨(1,-1),(2,2)⟩
  | (false,false), (false,true)  => ⟨(1,-2),(2,0)⟩
  | (false,false), (true,false)  => ⟨(2,1),(2,-2)⟩
  | (false,false), (true,true)   => ⟨(1,1),(0,2)⟩
  | (false,true),  (false,false) => ⟨(1,-2),(2,0)⟩
  | (false,true),  (false,true)  => ⟨(1,-3),(2,-2)⟩
  | (false,true),  (true,false)  => ⟨(0,1),(1,1)⟩
  | (false,true),  (true,true)   => ⟨(0,1),(1,1)⟩
  | (true,false),  (false,false) => ⟨(2,1),(2,-2)⟩
  | (true,false),  (false,true)  => ⟨(0,1),(1,1)⟩
  | (true,false),  (true,false)  => ⟨(0,1),(1,-2)⟩
  | (true,false),  (true,true)   => ⟨(0,2),(-2,2)⟩
  | (true,true),   (false,false) => ⟨(1,1),(0,2)⟩
  | (true,true),   (false,true)  => ⟨(0,1),(1,1)⟩
  | (true,true),   (true,false)  => ⟨(0,2),(-2,2)⟩
  | (true,true),   (true,true)   => ⟨(1,0),(1,-1)⟩

/-- The chosen basis is invertible and gives the required diagonal quadratic form. -/
private def Valid (A B : Bits) (M : Frame) : Prop :=
  revD M * D M = 1 ∧ quad A B M.p = 1 ∧ quad A B M.q = weight A B ∧
    quad A B (through M (1,1)) = 1 + weight A B

private theorem certificate (A B : Bits) : Valid A B (basis A B) := by
  rcases A with ⟨a,b⟩
  rcases B with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    unfold Valid <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Invertible plane substitution associated with a pair of bit labels. -/
def frameEquiv (A B : Bits) : Plane ≃ Plane where
  toFun := through (basis A B)
  invFun := back (basis A B)
  left_inv := undo_through _ (certificate A B).1
  right_inv := through_undo _ (certificate A B).1

theorem frameEquiv_apply (A B : Bits) (x : Plane) :
    frameEquiv A B x = through (basis A B) x := by rfl

private theorem r_through (p : Bool) (M : Frame) (s t : F) :
    r p (through M (s,t)) = r p M.p * s + r p M.q * t := by
  cases p <;> simp only [through, r]; ring1

private theorem c_through (q : Bool) (M : Frame) (s t : F) :
    c q (through M (s,t)) = c q M.p * s + c q M.q * t := by
  cases q <;> simp only [through, c]; ring1

private theorem polar (A B : Bits) (M : Frame) (s t : F) :
    quad A B (through M (s,t)) =
      quad A B M.p * s^2 + quad A B M.q * t^2 +
      (quad A B (through M (1,1)) - quad A B M.p - quad A B M.q) * s*t := by
  simp only [quad, r_through, c_through]
  ring1

theorem diagonal (A B : Bits) (s t : F) :
    quad A B (through (basis A B) (s,t)) = s^2 + weight A B * t^2 := by
  obtain ⟨_, hp, hq, hr⟩ := certificate A B
  rw [polar, hp, hq, hr]
  ring1

end BHP3Rect.Gauss
