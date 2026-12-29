module

public import Cyc22DigitsLabelCentralFlatQuadSevenHubs

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Sixth

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

open Unwind

variable {a d x w u v : F} {s t : Seat} {S : Finset Seat}

/-- The positive singletons. The negative ones are Low.nodes. -/
abbrev rest (D J : Keys) := (D ∪ J)ᶜ

/-- Squared difference of totals adjusted by the second-moment difference. -/
abbrev scalarHead (N P : Keys) :=
  (Low.total N - Low.total P)^2 + Low.second N - Low.second P

/-- Disjoint larger sets with one additional point and zero scalar test. -/
abbrev plusChoices (N : Keys) :=
  (Finset.powersetCard (N.card+1) Nᶜ).filter fun P => scalarHead N P = 0

theorem scalar_head (D J : Keys) :
    Low.head D J = scalarHead (Low.nodes D J) (rest D J) := by
  have hs : Low.total (D ∪ J) + Low.total (D ∩ J) = Low.total D + Low.total J := by
    unfold Low.total
    rw [Finset.sum_union_inter]
  have ht : Low.second (D ∪ J) + Low.second (D ∩ J) = Low.second D + Low.second J := by
    unfold Low.second
    rw [Finset.sum_union_inter]
  rw [Low.head,scalarHead,Low.nodes,rest,Low.total_compl,Low.second_compl,
    add_assoc _ (Low.second D),← hs,← ht]
  ring

theorem node_width (f : Frame Y T D J) :
    (Low.nodes D J).card = 2 ∨ (Low.nodes D J).card = 3 := by
  have h := Finset.card_sdiff_add_card_inter J D
  rw [Finset.inter_comm,f.j] at h
  have lo := f.lo
  have hi := f.hi
  unfold Low.nodes
  omega

theorem candidates (jet : Low.Jets q) (f : Frame Y T D J) (h : Singular q Y T D J) :
    rest D J ∈ plusChoices (Low.nodes D J) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
  · intro i hi
    exact Finset.mem_compl.mpr fun e => Finset.mem_compl.mp hi
      (Finset.mem_union.mpr (.inl (Finset.mem_inter.mp e).1))
  · have hcard := Finset.card_union_add_card_inter D J
    rw [f.d,f.j] at hcard
    rw [rest,Finset.card_compl,ZMod.card,Low.nodes]
    omega
  rw [← scalar_head]
  exact (Low.signed_zero_iff f).mp (jet.leading f h)

theorem anchor_nodes (f : Frame Y T D J) : onHub (Low.nodes D J) :=
  (node_width f).elim pair_hub triple_hub

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
