module

import RFCompactFinite
public import RFLossRoster

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss

open Module Filter Topology LocalChart Compactness Escape Decone Fibre
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} {w : I → ℂ}
  (P : Patch L) (a : Plan L w)
  (B : Tubes (centres P a)) {m : I → ℂ}
  (T : ∀ t, LocalPacket P a B m t) (hT : ∀ t, Captures P a t (T t).accept)

theorem finite_length [Fintype (Tag P w)] (η : I → ℂ) (he : Exhausts P a B T η)
    (Z : Tag P w → Finset (P.J → ℂ)) (hZ : Parts P a B T η Z) :
    Module.Finite ℂ (P.Scheme η) ∧ finrank ℂ (P.Scheme η) = ∑ t, cost P w t := by
  obtain ⟨Y, hY, hs⟩ := roster P a B T η he Z hZ
  have hu : P.Zeros η = (↑Y : Set (P.J → ℂ)) := Set.ext fun v => (hY v).symm
  have hk : IsCompact (P.Zeros η) := hu.symm ▸ Y.finite_toSet.isCompact
  let : Module.Finite ℂ (P.Scheme η) := (compact_affine (P.equations η) hk).1
  exact ⟨inferInstance, (total_length (P.equations η) Y hY).2.trans hs⟩

include hT in
theorem sum_near [Fintype (Tag P w)] (H : Hypotheses L w) (hm : Admissible L w m) :
    ∀ᶠ ε : ℂ in 𝓝[≠] 0, Module.Finite ℂ (P.Scheme (pencil w m ε)) ∧
      finrank ℂ (P.Scheme (pencil w m ε)) = ∑ t, cost P w t := by
  refine ((exhausts_near P a B T hT H hm).and (parts_near P a B T)).mono ?_
  intro ε he
  obtain ⟨Z, hZ⟩ := he.2
  exact finite_length P a B T _ he.1 Z hZ

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss
