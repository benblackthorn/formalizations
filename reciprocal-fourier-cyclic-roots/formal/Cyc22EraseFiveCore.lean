module

public import Cyc22EraseFiveVolume

public section

/- Two four-square adjugates: transposed physical labels, no inverse in this ring. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five
open scoped BigOperators Classical

/-- Matrix and two input vectors for testing the five support pairs. -/
structure Data (R : Type) where
  /-- Matrix acting on the two input vectors. -/
  m : G → G → R
  /-- First input vector on the length-twenty-two grid. -/
  x : G → R
  /-- Second input vector on the length-twenty-two grid. -/
  y : G → R

namespace Data
variable {R : Type} [CommRing R] (s : Data R) (i : Index)

/-- Matrix transform of the first vector. -/
@[expose] def X (k : G) : R := ∑ j : G, s.m k j * s.x j
/-- Matrix transform of the second vector. -/
@[expose] def Y (k : G) : R := ∑ j : G, s.m k j * s.y j

/-- Product of first inputs on A and their transforms off V. -/
@[expose] def D : R := (∏ k ∈ A i, s.x k) * ∏ j ∈ (V i)ᶜ, s.X j
/-- Product of second inputs on V and their transforms off A. -/
@[expose] def P : R := (∏ j ∈ V i, s.y j) * ∏ k ∈ (A i)ᶜ, s.Y k

/-- First support product with one input factor omitted. -/
@[expose] def u (k : G) : R := (∏ t ∈ (A i).erase k, s.x t) * ∏ j ∈ (V i)ᶜ, s.X j
/-- First support product with one transform factor omitted. -/
@[expose] def v (j : G) : R := (∏ k ∈ A i, s.x k) * ∏ t ∈ ((V i)ᶜ).erase j, s.X t
/-- Second support product with one input factor omitted. -/
@[expose] def r (j : G) : R := (∏ t ∈ (V i).erase j, s.y t) * ∏ k ∈ (A i)ᶜ, s.Y k
/-- Second support product with one transform factor omitted. -/
@[expose] def f (k : G) : R := (∏ j ∈ V i, s.y j) * ∏ t ∈ ((A i)ᶜ).erase k, s.Y t

/-- Doubled first transform cofactor extended by zero on V. -/
@[expose] def known (j : G) : R := if j ∈ V i then 0 else 2 * s.v i j

/-- Difference across opposite lifts minus the known odd contribution. -/
@[expose] def row (k : G) : R :=
  s.u i k - s.u i (other k) - ∑ j ∈ odd, s.m k j * s.known i j

/-- Matrix column restricted to the four even P lifts. -/
@[expose] def frontCol (j : G) : Col R :=
  ⟨s.m (p₀ i) j,s.m (p₁ i) j,s.m (p₂ i) j,s.m (p₃ i) j⟩

/-- Matrix on the four P lifts and first four odd I lifts. -/
@[expose] def front : Four R :=
  ⟨s.frontCol i (i₀ i),s.frontCol i (i₁ i),s.frontCol i (i₂ i),s.frontCol i (i₃ i)⟩

/-- Front adjugate solution with known entries scaled by the determinant. -/
@[expose] def B (j : G) : R :=
  if j = i₀ i then
    (s.front i).adj₀ (s.row i (p₀ i)) (s.row i (p₁ i)) (s.row i (p₂ i)) (s.row i (p₃ i))
  else if j = i₁ i then
    (s.front i).adj₁ (s.row i (p₀ i)) (s.row i (p₁ i)) (s.row i (p₂ i)) (s.row i (p₃ i))
  else if j = i₂ i then
    (s.front i).adj₂ (s.row i (p₀ i)) (s.row i (p₁ i)) (s.row i (p₂ i)) (s.row i (p₃ i))
  else if j = i₃ i then
    (s.front i).adj₃ (s.row i (p₀ i)) (s.row i (p₁ i)) (s.row i (p₂ i)) (s.row i (p₃ i))
  else (s.front i).det * s.known i j

/-- Odd part of the transform of the front solution. -/
@[expose] def diff (k : G) : R := ∑ j ∈ odd, s.m k j * s.B i j

/-- Scaled values on A extended using opposite lifts and the odd transform. -/
@[expose] def knownY (k : G) : R :=
  if k ∈ A i then (s.front i).det * s.u i k
  else (s.front i).det * s.u i (other k) + s.diff i k

/-- Rear right side after subtracting the known columns. -/
@[expose] def tailRow (j : G) : R :=
  22 * (s.front i).det * s.v i j - ∑ k ∈ rest i, s.m (-j) k * s.knownY i k

/-- Matrix column at the negatives of the first four even J lifts. -/
@[expose] def rearCol (k : G) : Col R :=
  ⟨s.m (-(j₀ i)) k,s.m (-(j₁ i)) k,s.m (-(j₂ i)) k,s.m (-(j₃ i)) k⟩

/-- Rear matrix with columns indexed by the four even Q lifts. -/
@[expose] def rear : Four R :=
  ⟨s.rearCol i (q₀ i),s.rearCol i (q₁ i),s.rearCol i (q₂ i),s.rearCol i (q₃ i)⟩

/-- First entry of the rear adjugate applied to the tail rows. -/
@[expose] def sum₀ : R :=
  (s.rear i).adj₀ (s.tailRow i (j₀ i)) (s.tailRow i (j₁ i)) (s.tailRow i (j₂ i))
    (s.tailRow i (j₃ i))
/-- Second entry of the rear adjugate applied to the tail rows. -/
@[expose] def sum₁ : R :=
  (s.rear i).adj₁ (s.tailRow i (j₀ i)) (s.tailRow i (j₁ i)) (s.tailRow i (j₂ i))
    (s.tailRow i (j₃ i))
/-- Third entry of the rear adjugate applied to the tail rows. -/
@[expose] def sum₂ : R :=
  (s.rear i).adj₂ (s.tailRow i (j₀ i)) (s.tailRow i (j₁ i)) (s.tailRow i (j₂ i))
    (s.tailRow i (j₃ i))
/-- Fourth entry of the rear adjugate applied to the tail rows. -/
@[expose] def sum₃ : R :=
  (s.rear i).adj₃ (s.tailRow i (j₀ i)) (s.tailRow i (j₁ i)) (s.tailRow i (j₂ i))
    (s.tailRow i (j₃ i))

/-- Recombined opposite values from the scaled sums and differences. -/
@[expose] def Z (k : G) : R :=
  if k = q₀ i then s.sum₀ i + (s.rear i).det * s.diff i (q₀ i)
  else if k = other (q₀ i) then s.sum₀ i - (s.rear i).det * s.diff i (q₀ i)
  else if k = q₁ i then s.sum₁ i + (s.rear i).det * s.diff i (q₁ i)
  else if k = other (q₁ i) then s.sum₁ i - (s.rear i).det * s.diff i (q₁ i)
  else if k = q₂ i then s.sum₂ i + (s.rear i).det * s.diff i (q₂ i)
  else if k = other (q₂ i) then s.sum₂ i - (s.rear i).det * s.diff i (q₂ i)
  else if k = q₃ i then s.sum₃ i + (s.rear i).det * s.diff i (q₃ i)
  else if k = other (q₃ i) then s.sum₃ i - (s.rear i).det * s.diff i (q₃ i)
  else 2 * (s.rear i).det * s.knownY i k

/-- Final contraction of the reconstructed vector with the second support cofactors. -/
@[expose] def test : R :=
  (∑ j ∈ V i, s.r i j * (∑ k : G, s.m (-j) k * s.Z i k)) -
    22 * ∑ k ∈ (A i)ᶜ, s.f i k * s.Z i k

end Data

/-- Complex Fourier data of the indexed support pair. -/
@[expose] def complex (i : Index) (q : ℂ) : Data ℂ := ⟨coeff q,h i q,w i q⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five
end
