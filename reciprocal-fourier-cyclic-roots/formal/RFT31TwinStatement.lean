module

public import RFT31EdgeSphere

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Twin

open BoundaryFibre

/-- Pair of complex coordinate families indexed by the input set. -/
abbrev Slots (I : Type) := (I → ℂ) × (I → ℂ)

variable {I K : Type} [Fintype I] [Fintype K]

/-- Product of the two coordinates at the anchor. -/
noncomputable abbrev radial (o : I) (q : Slots I) := q.1 o * q.2 o

/-- A compact envelope, not asserted equal to the exact graph closure.
The two limit vectors carry opposite Fourier matrices and the same weight. -/
abbrev joint (A B : K → I → ℂ) (w : K → ℂ) (o : I) : Set (Slots I) :=
  {q | q.1 ∈ closure (spherical A B w) ∧ q.2 ∈ closure (spherical B A w) ∧
    (∀ i : I, q.1 i * q.2 i = radial o q) ∧
    ∀ k : K, read A q.1 k * read B q.2 k = radial o q * w k}

/-- At infinity one of the two denominator representatives survives. -/
@[expose] def separates (A B : K → I → ℂ) (w : K → ℂ) (o : I) (k l : K) : Prop :=
  ∀ q ∈ joint A B w o, radial o q = 0 → read A q.1 l ≠ 0 ∨ read B q.2 k ≠ 0

/-- Forward reading times a reciprocal reading at a possibly different label. -/
noncomputable abbrev mixed (A B : K → I → ℂ) (k l : K) (x : I → ℂ) :=
  read A x k * read B (inverse x) l

/-- Sum of the norms of the two cross-indexed readings. -/
noncomputable abbrev denom (A B : K → I → ℂ) (k l : K) (q : Slots I) :=
  ‖read A q.1 l‖ + ‖read B q.2 k‖

/-- Weighted sum of reading norms divided by the cross-indexed denominator. -/
noncomputable abbrev gain (A B : K → I → ℂ) (w : K → ℂ) (k l : K) (q : Slots I) :=
  (‖read A q.1 k‖ * ‖w l‖ + ‖read B q.2 l‖ * ‖w k‖) / denom A B k l q

end Legendre.Kary.Signed.Laurent.FourierNewton.Twin
