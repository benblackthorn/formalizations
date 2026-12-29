module

public import Cyc22EraseFiveTrace

public section

/- Column convention. Neither Cramer's identity nor transport in this file
   assumes invertibility, a field, or characteristic zero. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five
open scoped BigOperators Classical

/-- Column of four coefficients over the test ring. -/
structure Col (R : Type) where
  /-- First entry of the four-component column. -/
  a : R
  /-- Second entry of the four-component column. -/
  b : R
  /-- Third entry of the four-component column. -/
  c : R
  /-- Fourth entry of the four-component column. -/
  d : R

/-- Four columns over the test ring. -/
structure Four (R : Type) where
  /-- First column in the four-column determinant calculation. -/
  p : Col R
  /-- Second column in the four-column determinant calculation. -/
  q : Col R
  /-- Third column in the four-column determinant calculation. -/
  r : Col R
  /-- Fourth column in the four-column determinant calculation. -/
  s : Col R

namespace Four
variable {R : Type} [CommRing R]

/-- Three by three determinant in row order. -/
@[expose] def small (a b c d e f g h k : R) : R :=
  a*(e*k-f*h) + b*(f*g-d*k) + c*(d*h-e*g)

/-- Alternating four-column determinant expanded on the first row. -/
@[expose] def volume (x y z t : Col R) : R :=
  x.a * small y.b z.b t.b y.c z.c t.c y.d z.d t.d -
  x.b * small y.a z.a t.a y.c z.c t.c y.d z.d t.d +
  x.c * small y.a z.a t.a y.b z.b t.b y.d z.d t.d -
  x.d * small y.a z.a t.a y.b z.b t.b y.c z.c t.c

/-- Linear combination of four columns with the given coefficients. -/
@[expose] def blend (p q r s : Col R) (u v w t : R) : Col R :=
  ⟨p.a*u + q.a*v + r.a*w + s.a*t, p.b*u + q.b*v + r.b*w + s.b*t,
   p.c*u + q.c*v + r.c*w + s.c*t, p.d*u + q.d*v + r.d*w + s.d*t⟩

theorem expand (p q r s : Col R) (u v w t : R) (a b c : Col R) :
    volume (blend p q r s u v w t) a b c =
      volume p a b c*u + volume q a b c*v + volume r a b c*w + volume s a b c*t := by
  simp only [volume,blend]
  ring

theorem vanish₀ (a b c : Col R) : volume a a b c = 0 := by
  unfold volume small
  ring

theorem vanish₁ (a b c : Col R) : volume b a b c = 0 := by
  unfold volume small
  ring

theorem vanish₂ (a b c : Col R) : volume c a b c = 0 := by
  unfold volume small
  ring

theorem rotate₁ (p q r s : Col R) : volume q p r s = -volume p q r s := by
  unfold volume small
  ring

theorem rotate₂ (p q r s : Col R) : volume r p q s = volume p q r s := by
  unfold volume small
  ring

theorem rotate₃ (p q r s : Col R) : volume s p q r = -volume p q r s := by
  unfold volume small
  ring

variable (m : Four R)

/-- Determinant of the four-column array. -/
@[expose] def det : R := volume m.p m.q m.r m.s
/-- Determinant with the first column replaced by the input vector. -/
@[expose] def adj₀ (x y z t : R) : R := volume ⟨x,y,z,t⟩ m.q m.r m.s
/-- Determinant with the second column replaced by the input vector. -/
@[expose] def adj₁ (x y z t : R) : R := -volume ⟨x,y,z,t⟩ m.p m.r m.s
/-- Determinant with the third column replaced by the input vector. -/
@[expose] def adj₂ (x y z t : R) : R := volume ⟨x,y,z,t⟩ m.p m.q m.s
/-- Determinant with the fourth column replaced by the input vector. -/
@[expose] def adj₃ (x y z t : R) : R := -volume ⟨x,y,z,t⟩ m.p m.q m.r

theorem solves {x y z a u v w t : R}
    (one : x = m.p.a*u + m.q.a*v + m.r.a*w + m.s.a*t)
    (two : y = m.p.b*u + m.q.b*v + m.r.b*w + m.s.b*t)
    (three : z = m.p.c*u + m.q.c*v + m.r.c*w + m.s.c*t)
    (four : a = m.p.d*u + m.q.d*v + m.r.d*w + m.s.d*t) :
    m.adj₀ x y z a = m.det*u ∧ m.adj₁ x y z a = m.det*v ∧
    m.adj₂ x y z a = m.det*w ∧ m.adj₃ x y z a = m.det*t := by
  have eq : (⟨x,y,z,a⟩ : Col R) = blend m.p m.q m.r m.s u v w t := by
    rw [one,two,three,four]; rfl
  unfold adj₀ adj₁ adj₂ adj₃ det
  rw [eq]
  refine ⟨?_,?_,?_,?_⟩
  · rw [expand,vanish₀,vanish₁,vanish₂]
    ring
  · rw [expand,vanish₀,vanish₁,vanish₂,rotate₁ m.p m.q m.r m.s]
    ring
  · rw [expand,vanish₀,vanish₁,vanish₂,rotate₂ m.p m.q m.r m.s]
    ring
  · rw [expand,vanish₀,vanish₁,vanish₂,rotate₃ m.p m.q m.r m.s]
    ring

end Four
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five
end
