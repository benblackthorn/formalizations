module

public import RFLossRegions
public import RFLossUnbalanced

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss

open Module Filter Topology LocalChart Compactness Escape Decone Fibre
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} {w : I → ℂ}
  (P : Patch L) (a : Plan L w)
  (B : Tubes (centres P a)) {m : I → ℂ}

/-- Predicate on a weight vector and an ambient point. -/
abbrev Test (I E : Type*) := (I → ℂ) → E → Prop

/-- A local account is a finite, *exact* roster in the original
decone, inside its designated projective region, with actual lengths. -/
abbrev Account (η : I → ℂ) (test : Test I E) (O : Set E) (n : ℕ)
    (Z : Finset (P.J → ℂ)) : Prop :=
  (∀ v, v ∈ Z ↔ v ∈ P.Zeros η ∧ test η (P.representative v)) ∧
  (∀ v ∈ Z, P.representative v ∈ O) ∧
  (∑ v ∈ Z, FreeBasis.pointLength (P.equations η) v) = n

/-- Scale-invariant test with the assigned local length near the punctured parameter origin. -/
structure Packet (w m : I → ℂ) (O : Set E) (n : ℕ) where
  /-- Predicate admitting a point and its weights to the local region. -/
  accept : Test I E
  invariant : ∀ η z (c : ℂ), c ≠ 0 → accept η (c • z) → accept η z
  exact_near : ∀ᶠ ε : ℂ in 𝓝[≠] 0,
    ∃ Z : Finset (P.J → ℂ), Account P (pencil w m ε) accept O n Z

/-- Local test and length data for one tagged region. -/
abbrev LocalPacket (m : I → ℂ) (t : Tag P w) :=
  Packet P w m (B.region t) (cost P w t)

/-- Neighbourhood condition for an interior tag or boundary chart condition for a flat. -/
abbrev Captures : Tag P w → Test I E → Prop :=
  Sum.elim
    (fun p test => ∀ u ∈ unitCritical L w, P.readings u = p.val →
      ∀ᶠ z in 𝓝 u, ∀ η, test η z)
    (fun r test => BoundaryCover (atFlat a r) test)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss
