module

import RFLossCost
public import RFLossSum

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss

open Module Filter Topology LocalChart Compactness Escape Decone Fibre
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} {w : I → ℂ}

/-- No length formula from the literature is needed for this equality.
Every active label contributes one on every sufficiently small nonzero
fibre. The special ordinary algebra may itself be nonreduced. -/
theorem conservation (P : Patch L) (H : Hypotheses L w) (m : I → ℂ)
    (hm : Admissible L w m) :
    Module.Finite ℂ (P.Scheme w) ∧
      ∀ᶠ ε : ℂ in 𝓝[≠] 0, Module.Finite ℂ (P.Scheme (pencil w m ε)) ∧
        finrank ℂ (P.Scheme (pencil w m ε)) =
          finrank ℂ (P.Scheme w) + Nat.card (Boundary L w) := by
  classical
  obtain ⟨a⟩ := plan_exists L H
  obtain ⟨B⟩ := regions P a H
  obtain ⟨T, hT⟩ := atlas_exists P a B H hm
  obtain ⟨hf, hz⟩ := P.special_finite H
  let : Module.Finite ℂ (P.Scheme w) := hf
  let : Fintype (P.Zeros w) := hz.fintype
  let : Fintype (Boundary L w) := Fintype.ofFinite _
  refine ⟨hf, (sum_near P a B T hT H hm).mono ?_⟩
  exact fun _ h => ⟨h.1, h.2.trans (total_cost P (w := w))⟩

/-- This conclusion holds on the very same pencil, simultaneously
with all individual weights nonzero and no active flat. -/
theorem generic_near (P : Patch L) (H : Hypotheses L w) (m : I → ℂ)
    (hm : Admissible L w m) :
    ∀ᶠ ε : ℂ in 𝓝[≠] 0, (∀ i, pencil w m ε i ≠ 0) ∧
      (∑ i, pencil w m ε i = 0) ∧ (∀ R, ¬ Active L (pencil w m ε) R) ∧
      Module.Finite ℂ (P.Scheme (pencil w m ε)) ∧
      finrank ℂ (P.Scheme (pencil w m ε)) =
        finrank ℂ (P.Scheme w) + Nat.card (Boundary L w) := by
  filter_upwards [nonzero_near m H.weight_ne, unbalanced_near hm,
    (conservation P H m hm).2] with ε he hu hc
  exact ⟨he, moving_total hm H.total ε, hu, hc⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss
