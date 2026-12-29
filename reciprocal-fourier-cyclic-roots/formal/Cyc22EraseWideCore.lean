module

public import Cyc22EraseWideTrace

public section

/- All operations in the test are integral, with two explicit three-square adjugates. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Wide
open scoped BigOperators Classical

/-- Three by three matrix of scalars for the wide test. -/
structure Three (R : Type) where
  /-- Entry in row 1 and column 1 of the three by three wide test matrix. -/
  a : R
  /-- Entry in row 1 and column 2 of the three by three wide test matrix. -/
  b : R
  /-- Entry in row 1 and column 3 of the three by three wide test matrix. -/
  c : R
  /-- Entry in row 2 and column 1 of the three by three wide test matrix. -/
  d : R
  /-- Entry in row 2 and column 2 of the three by three wide test matrix. -/
  e : R
  /-- Entry in row 2 and column 3 of the three by three wide test matrix. -/
  f : R
  /-- Entry in row 3 and column 1 of the three by three wide test matrix. -/
  g : R
  /-- Entry in row 3 and column 2 of the three by three wide test matrix. -/
  h : R
  /-- Entry in row 3 and column 3 of the three by three wide test matrix. -/
  k : R

namespace Three
variable {R : Type} [CommRing R] (m : Three R)

/-- Determinant of the three by three wide test matrix. -/
@[expose] def det : R :=
  m.a * (m.e*m.k-m.f*m.h) + m.b * (m.f*m.g-m.d*m.k) + m.c * (m.d*m.h-m.e*m.g)
/-- First entry of the wide test adjugate applied to the right side. -/
@[expose] def adj₀ (x y z : R) : R :=
  (m.e*m.k-m.f*m.h)*x + (m.c*m.h-m.b*m.k)*y + (m.b*m.f-m.c*m.e)*z
/-- Second entry of the wide test adjugate applied to the right side. -/
@[expose] def adj₁ (x y z : R) : R :=
  (m.f*m.g-m.d*m.k)*x + (m.a*m.k-m.c*m.g)*y + (m.c*m.d-m.a*m.f)*z
/-- Third entry of the wide test adjugate applied to the right side. -/
@[expose] def adj₂ (x y z : R) : R :=
  (m.d*m.h-m.e*m.g)*x + (m.b*m.g-m.a*m.h)*y + (m.a*m.e-m.b*m.d)*z

theorem solves {x y z u v w : R}
    (one : x = m.a * u + m.b * v + m.c * w)
    (two : y = m.d * u + m.e * v + m.f * w)
    (three : z = m.g * u + m.h * v + m.k * w) :
    m.adj₀ x y z = m.det * u ∧ m.adj₁ x y z = m.det * v ∧
    m.adj₂ x y z = m.det * w := by
  rw [one,two,three]
  unfold adj₀ adj₁ adj₂ det
  exact ⟨by ring,by ring,by ring⟩

end Three

/-- Matrix and two vectors for the wide support tests. -/
structure Data (R : Type) where
  /-- Matrix acting on the two wide inputs. -/
  m : G → G → R
  /-- First grid function for the wide test. -/
  x : G → R
  /-- Second grid function for the wide test. -/
  y : G → R

namespace Data
variable {R : Type} [CommRing R] (s : Data R) (i : Index)

/-- Matrix transform of the first wide vector. -/
@[expose] def X (k : G) : R := ∑ j : G, s.m k j * s.x j
/-- Matrix transform of the second wide vector. -/
@[expose] def Y (k : G) : R := ∑ j : G, s.m k j * s.y j

/-- Product of first wide inputs on A and their transforms off V. -/
@[expose] def D : R := (∏ k ∈ A i, s.x k) * ∏ j ∈ (V i)ᶜ, s.X j
/-- Product of second wide inputs on V and their transforms off A. -/
@[expose] def P : R := (∏ j ∈ V i, s.y j) * ∏ k ∈ (A i)ᶜ, s.Y k

/-- First wide product with one input factor omitted. -/
@[expose] def u (k : G) : R := (∏ t ∈ (A i).erase k, s.x t) * ∏ j ∈ (V i)ᶜ, s.X j
/-- First wide product with one transform factor omitted. -/
@[expose] def v (j : G) : R := (∏ k ∈ A i, s.x k) * ∏ t ∈ ((V i)ᶜ).erase j, s.X t
/-- Second wide product with one input factor omitted. -/
@[expose] def r (j : G) : R := (∏ t ∈ (V i).erase j, s.y t) * ∏ k ∈ (A i)ᶜ, s.Y k
/-- Second wide product with one transform factor omitted. -/
@[expose] def f (k : G) : R := (∏ j ∈ V i, s.y j) * ∏ t ∈ ((A i)ᶜ).erase k, s.Y t

/-- Doubled transform cofactor off the wide column support, zero on it. -/
@[expose] def known (j : G) : R := if j ∈ V i then 0 else 2 * s.v i j

/-- Difference of opposite wide cofactors after removing known odd contributions. -/
@[expose] def row (k : G) : R :=
  s.u i k - s.u i (other k) - ∑ j ∈ odd, s.m k j * s.known i j

/-- Three by three front matrix at the P triad and the first three odd I lifts. -/
@[expose] def front : Three R :=
  ⟨s.m (p₀ i) (i₀ i),s.m (p₀ i) (i₁ i),s.m (p₀ i) (i₂ i),
   s.m (p₁ i) (i₀ i),s.m (p₁ i) (i₁ i),s.m (p₁ i) (i₂ i),
   s.m (p₂ i) (i₀ i),s.m (p₂ i) (i₁ i),s.m (p₂ i) (i₂ i)⟩

/-- Wide front adjugate solution extended by scaled known values. -/
@[expose] def B (j : G) : R :=
  if j = i₀ i then (s.front i).adj₀ (s.row i (p₀ i)) (s.row i (p₁ i)) (s.row i (p₂ i))
  else if j = i₁ i then (s.front i).adj₁ (s.row i (p₀ i)) (s.row i (p₁ i)) (s.row i (p₂ i))
  else if j = i₂ i then (s.front i).adj₂ (s.row i (p₀ i)) (s.row i (p₁ i)) (s.row i (p₂ i))
  else (s.front i).det * s.known i j

/-- Odd transform of the wide front solution. -/
@[expose] def diff (k : G) : R := ∑ j ∈ odd, s.m k j * s.B i j

/-- Scaled wide cofactors extended by the opposite-position transform difference. -/
@[expose] def knownY (k : G) : R :=
  if k ∈ A i then (s.front i).det * s.u i k
  else (s.front i).det * s.u i (other k) + s.diff i k

/-- Wide rear right side after removing the known columns. -/
@[expose] def tailRow (j : G) : R :=
  22 * (s.front i).det * s.v i j - ∑ k ∈ rest i, s.m (-j) k * s.knownY i k

/-- Three by three rear matrix at the negated J lifts and Q triad. -/
@[expose] def rear : Three R :=
  ⟨s.m (-(j₀ i)) (q₀ i),s.m (-(j₀ i)) (q₁ i),s.m (-(j₀ i)) (q₂ i),
   s.m (-(j₁ i)) (q₀ i),s.m (-(j₁ i)) (q₁ i),s.m (-(j₁ i)) (q₂ i),
   s.m (-(j₂ i)) (q₀ i),s.m (-(j₂ i)) (q₁ i),s.m (-(j₂ i)) (q₂ i)⟩

/-- First coordinate of the wide rear adjugate acting on the tail rows. -/
@[expose] def sum₀ : R :=
  (s.rear i).adj₀ (s.tailRow i (j₀ i)) (s.tailRow i (j₁ i)) (s.tailRow i (j₂ i))
/-- Second coordinate of the wide rear adjugate acting on the tail rows. -/
@[expose] def sum₁ : R :=
  (s.rear i).adj₁ (s.tailRow i (j₀ i)) (s.tailRow i (j₁ i)) (s.tailRow i (j₂ i))
/-- Third coordinate of the wide rear adjugate acting on the tail rows. -/
@[expose] def sum₂ : R :=
  (s.rear i).adj₂ (s.tailRow i (j₀ i)) (s.tailRow i (j₁ i)) (s.tailRow i (j₂ i))

/-- Wide reconstruction from the three opposite sums and their differences. -/
@[expose] def Z (k : G) : R :=
  if k = q₀ i then s.sum₀ i + (s.rear i).det * s.diff i (q₀ i)
  else if k = other (q₀ i) then s.sum₀ i - (s.rear i).det * s.diff i (q₀ i)
  else if k = q₁ i then s.sum₁ i + (s.rear i).det * s.diff i (q₁ i)
  else if k = other (q₁ i) then s.sum₁ i - (s.rear i).det * s.diff i (q₁ i)
  else if k = q₂ i then s.sum₂ i + (s.rear i).det * s.diff i (q₂ i)
  else if k = other (q₂ i) then s.sum₂ i - (s.rear i).det * s.diff i (q₂ i)
  else 2 * (s.rear i).det * s.knownY i k

/-- Final wide contraction using the second support cofactors. -/
@[expose] def test : R :=
  (∑ j ∈ V i, s.r i j * (∑ k : G, s.m (-j) k * s.Z i k)) -
    22 * ∑ k ∈ (A i)ᶜ, s.f i k * s.Z i k

end Data

/-- Complex Fourier data for the wide configuration. -/
@[expose] def complex (i : Index) (q : ℂ) : Data ℂ := ⟨coeff q,h i q,w i q⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Wide
end
