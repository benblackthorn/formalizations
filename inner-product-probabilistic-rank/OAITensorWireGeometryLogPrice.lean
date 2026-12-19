module

/- Adapted from OpenAI Math (Apache-2.0), d8a83e95f. Changes listed in PROVENANCE.md. -/

public import OAITensorLayout
public import OAITensorWireGeometryDefs

/-! # Geometry interface: deriving the laws from prices -/

public section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

/-- Log prices on any site type `S`. Values on zero tensors don't matter. -/
structure LogPrice (S : Type) where
  /-- Assigns a real log price to a complex tensor on a finite index type with a given layout. -/
  val : ∀ {X : Type} [Finite X], Layout S X → (X → ℂ) → ℝ
  /-- The distance matrix on sites used to price wires. -/
  d : Distance S
  /-- The allowance above the larger log price when both summands and their sum are nonzero. -/
  penalty : ℝ
  penalty_nonneg : 0 ≤ penalty
  restriction : ∀ {X Y : Type} [Finite X] [Finite Y]
    {L : Layout S X} {T : X → ℂ} {M : Layout S Y} {U : Y → ℂ},
    U ≠ 0 → L.Res T M U → val M U ≤ val L T
  prod : ∀ {X Y : Type} [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T : X → ℂ} {U : Y → ℂ},
    T ≠ 0 → U ≠ 0 → val (L.prod M) (tmul T U) = val L T + val M U
  pow : ∀ {X : Type} [Finite X] (L : Layout S X) {T : X → ℂ},
    T ≠ 0 → ∀ n, val (L.pow n) (tpow T n) = n * val L T
  wire : ∀ (s t : S) (X : Type) [Finite X] [Nonempty X],
    val (Layout.wire s t X) (wire X ℂ) = d s t * bits X
  add : ∀ {X : Type} [Finite X] (L : Layout S X) {T U : X → ℂ},
    T ≠ 0 → U ≠ 0 → T + U ≠ 0 → val L (T + U) ≤ max (val L T) (val L U) + penalty

/-- Asserts `WireLaws` for the distance matrix of every log price on finite nonempty sites. -/
class PriceGeometry : Prop where
  laws {S : Type} [Finite S] [Nonempty S] (P : LogPrice S) : WireLaws P.d

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
