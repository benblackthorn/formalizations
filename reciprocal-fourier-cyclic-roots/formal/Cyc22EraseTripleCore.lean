module

public import Cyc22EraseTripleTrace

public section

/- Only two by two determinants. All weights are integral omitted products. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Triple
open scoped BigOperators Classical

/-- Two by two matrix recorded by four scalar entries. -/
structure Two (R : Type) where
  /-- Upper left entry of the two by two triple test matrix. -/
  a : R
  /-- Upper right entry of the two by two triple test matrix. -/
  b : R
  /-- Lower left entry of the two by two triple test matrix. -/
  c : R
  /-- Lower right entry of the two by two triple test matrix. -/
  d : R

namespace Two
variable {R : Type} [CommRing R] (g : Two R)
/-- Determinant of the two by two triple test matrix. -/
@[expose] def det : R := g.a * g.d - g.b * g.c
/-- First entry of the triple test adjugate applied to the right side. -/
@[expose] def adj₀ (x y : R) : R := g.d * x - g.b * y
/-- Second entry of the triple test adjugate applied to the right side. -/
@[expose] def adj₁ (x y : R) : R := g.a * y - g.c * x

theorem solves {x y u v : R}
    (one : x = g.a * u + g.b * v) (two : y = g.c * u + g.d * v) :
    g.adj₀ x y = g.det * u ∧ g.adj₁ x y = g.det * v := by
  rw [one,two]
  unfold adj₀ adj₁ det
  constructor <;> ring

end Two

/-- Matrix and two vectors for the triple support tests. -/
structure Data (R : Type) where
  /-- Matrix acting on the two triple inputs. -/
  m : G → G → R
  /-- First grid function for the triple test. -/
  x : G → R
  /-- Second grid function for the triple test. -/
  y : G → R

namespace Data
variable {R : Type} [CommRing R] (s : Data R) (i : Index)

/-- Matrix transform of the first triple vector. -/
@[expose] def X (k : G) : R := ∑ j : G, s.m k j * s.x j
/-- Matrix transform of the second triple vector. -/
@[expose] def Y (k : G) : R := ∑ j : G, s.m k j * s.y j

/-- Product of first triple inputs on A and their transforms off V. -/
@[expose] def D : R := (∏ k ∈ A i, s.x k) * ∏ j ∈ (V i)ᶜ, s.X j
/-- Product of second triple inputs on V and their transforms off A. -/
@[expose] def P : R := (∏ j ∈ V i, s.y j) * ∏ k ∈ (A i)ᶜ, s.Y k

/-- First triple product with one input factor omitted. -/
@[expose] def u (k : G) : R := (∏ t ∈ (A i).erase k, s.x t) * ∏ j ∈ (V i)ᶜ, s.X j
/-- First triple product with one transform factor omitted. -/
@[expose] def v (j : G) : R := (∏ k ∈ A i, s.x k) * ∏ t ∈ ((V i)ᶜ).erase j, s.X t
/-- Second triple product with one input factor omitted. -/
@[expose] def r (j : G) : R := (∏ t ∈ (V i).erase j, s.y t) * ∏ k ∈ (A i)ᶜ, s.Y k
/-- Second triple product with one transform factor omitted. -/
@[expose] def f (k : G) : R := (∏ j ∈ V i, s.y j) * ∏ t ∈ ((A i)ᶜ).erase k, s.Y t

/-- Doubled transform cofactor off the triple column support, zero on it. -/
@[expose] def known (j : G) : R := if j ∈ V i then 0 else 2 * s.v i j

/-- Difference of opposite triple cofactors after removing known odd contributions. -/
@[expose] def row (k : G) : R :=
  s.u i k - s.u i (other k) - ∑ j ∈ odd, s.m k j * s.known i j

/-- Two by two front matrix at the first dyad and the first two odd triad lifts. -/
@[expose] def front : Two R :=
  ⟨s.m (p₀ i) (i₀ i),s.m (p₀ i) (i₁ i),s.m (p₁ i) (i₀ i),s.m (p₁ i) (i₁ i)⟩

/-- Triple front adjugate solution extended by scaled known values. -/
@[expose] def B (j : G) : R :=
  if j = i₀ i then (s.front i).adj₀ (s.row i (p₀ i)) (s.row i (p₁ i))
  else if j = i₁ i then (s.front i).adj₁ (s.row i (p₀ i)) (s.row i (p₁ i))
  else (s.front i).det * s.known i j

/-- Odd transform of the triple front solution. -/
@[expose] def diff (k : G) : R := ∑ j ∈ odd, s.m k j * s.B i j

/-- Scaled triple cofactors extended by the opposite-position transform difference. -/
@[expose] def knownY (k : G) : R :=
  if k ∈ A i then (s.front i).det * s.u i k
  else (s.front i).det * s.u i (other k) + s.diff i k

/-- Triple rear right side after removing the known columns. -/
@[expose] def tailRow (j : G) : R :=
  22 * (s.front i).det * s.v i j - ∑ k ∈ rest i, s.m (-j) k * s.knownY i k

/-- Two by two rear matrix at the negated J lifts and second dyad. -/
@[expose] def rear : Two R :=
  ⟨s.m (-(j₀ i)) (q₀ i),s.m (-(j₀ i)) (q₁ i),
    s.m (-(j₁ i)) (q₀ i),s.m (-(j₁ i)) (q₁ i)⟩

/-- First triple rear adjugate value giving the scaled sum at the first Q key. -/
@[expose] def sum₀ : R := (s.rear i).adj₀ (s.tailRow i (j₀ i)) (s.tailRow i (j₁ i))
/-- Second triple rear adjugate value giving the scaled sum at the second Q key. -/
@[expose] def sum₁ : R := (s.rear i).adj₁ (s.tailRow i (j₀ i)) (s.tailRow i (j₁ i))

/-- Triple reconstruction from the two opposite sums and their differences. -/
@[expose] def Z (k : G) : R :=
  if k = q₀ i then s.sum₀ i + (s.rear i).det * s.diff i (q₀ i)
  else if k = other (q₀ i) then s.sum₀ i - (s.rear i).det * s.diff i (q₀ i)
  else if k = q₁ i then s.sum₁ i + (s.rear i).det * s.diff i (q₁ i)
  else if k = other (q₁ i) then s.sum₁ i - (s.rear i).det * s.diff i (q₁ i)
  else 2 * (s.rear i).det * s.knownY i k

/-- Final triple contraction using the second support cofactors. -/
@[expose] def test : R :=
  (∑ j ∈ V i, s.r i j * (∑ k : G, s.m (-j) k * s.Z i k)) -
    22 * ∑ k ∈ (A i)ᶜ, s.f i k * s.Z i k

end Data

/-- Complex Fourier data for the triple configuration. -/
@[expose] def complex (i : Index) (q : ℂ) : Data ℂ := ⟨coeff q,h i q,w i q⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Triple
end
