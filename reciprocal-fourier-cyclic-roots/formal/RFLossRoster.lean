module

public import RFLossExhaust
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss

open Module Filter Topology LocalChart Compactness Escape Decone Fibre
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} {w : I → ℂ}
  (P : Patch L) (a : Plan L w)
  (B : Tubes (centres P a)) {m : I → ℂ}
  (T : ∀ t, LocalPacket P a B m t)

/-- Exposure of every original decone solution and additivity of
its actual stalk length. A point in two windows would project into
two disjoint regions. -/
theorem roster [Fintype (Tag P w)] (η : I → ℂ) (he : Exhausts P a B T η)
    (Z : Tag P w → Finset (P.J → ℂ)) (hZ : Parts P a B T η Z) :
    ∃ Y : Finset (P.J → ℂ), (∀ v, v ∈ Y ↔ v ∈ P.Zeros η) ∧
      (∑ v ∈ Y, FreeBasis.pointLength (P.equations η) v) = ∑ t, cost P w t := by
  classical
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Tag P w))) Z := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact hij (B.unique i j _ ((hZ i).2.1 v hv) ((hZ j).2.1 v hv'))
  refine ⟨Finset.univ.biUnion Z, ?_, ?_⟩
  · intro v
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨t, _, hv⟩
      exact (((hZ t).1 v).mp hv).1
    · intro hv
      obtain ⟨t, ht⟩ := he v hv
      exact ⟨t, Finset.mem_univ t, ((hZ t).1 v).mpr ⟨hv, ht⟩⟩
  · rw [Finset.sum_biUnion hd]
    exact Finset.sum_congr rfl fun t _ => (hZ t).2.2

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss
