module

public import Cyc22DigitsLabelCentralFlatOrbitStems
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Seven weight patterns force whole blocks, empty blocks
or one member of a two-element block. Each surviving choice
below is identified at its actual normalized digits. -/
theorem occupancy_cut {A B D E G : Keys} (h : Blocks A B D E G)
    (hp : BucketPattern A.card B.card D.card E.card G.card) :
    Cut (bands A B D E G) := by
  rcases hp with
    ⟨a,b,d,e,g⟩|⟨a,b,d,e,g⟩|⟨a,b,d,e,g⟩|⟨a,b,d,e,g⟩|
    ⟨a,b,d,e,g⟩|⟨a,b,d,e,g⟩|⟨a,b,d,e,g⟩
  · rw [Finset.card_eq_zero.mp a,Finset.card_eq_zero.mp d,Finset.card_eq_zero.mp e]
    rcases pick_one h.two b with i|i <;> rcases pick_one h.nine g with j|j <;> rw [i,j]
    · exact in_stem 0 (.inl (by decide))
    · exact in_stem 1 (.inl (by decide))
    · exact in_stem 1 (.inr (by decide))
    · exact in_stem 0 (.inr (by decide))
  · rw [take_all h.one a (by decide),Finset.card_eq_zero.mp b,Finset.card_eq_zero.mp d,
      Finset.card_eq_zero.mp e]
    rcases pick_one h.nine g with j|j <;> rw [j]
    · exact in_stem 2 (.inr (by decide))
    · exact in_stem 2 (.inl (by decide))
  · rw [Finset.card_eq_zero.mp d,take_all h.eight e (by decide),Finset.card_eq_zero.mp g]
    rcases pick_one h.one a with i|i <;> rcases pick_one h.two b with j|j <;> rw [i,j]
    · exact in_stem 4 (.inr (by decide))
    · exact in_stem 3 (.inr (by decide))
    · exact in_stem 3 (.inl (by decide))
    · exact in_stem 4 (.inl (by decide))
  · rw [take_all h.two b (by decide),Finset.card_eq_zero.mp e,Finset.card_eq_zero.mp g]
    rcases pick_one h.one a with i|i <;> rcases pick_one h.six d with j|j <;> rw [i,j]
    · exact in_stem 5 (.inl (by decide))
    · exact .inr (.inl (.inl (by decide)))
    · exact .inr (.inl (.inr (by decide)))
    · exact in_stem 5 (.inr (by decide))
  · rw [Finset.card_eq_zero.mp b,take_all h.six d (by decide),Finset.card_eq_zero.mp e]
    rcases pick_one h.one a with i|i <;> rcases pick_one h.nine g with j|j <;> rw [i,j]
    · exact .inl (.inr (.inr (.inl (by rw [punctured_labels]; decide))))
    · exact .inr (.inr (.inl (.inl (by decide))))
    · exact .inr (.inr (.inl (.inr (by decide))))
    · exact .inl (.inr (.inr (.inr (by rw [punctured_labels]; decide))))
  · rw [Finset.card_eq_zero.mp a,take_all h.two b (by decide),Finset.card_eq_zero.mp d,
      Finset.card_eq_zero.mp e,take_all h.nine g (by decide)]
    exact .inl (.inr (.inl (by decide)))
  · rw [Finset.card_eq_zero.mp a,take_all h.six d (by decide),
      take_all h.eight e (by decide),Finset.card_eq_zero.mp g]
    rcases pick_one h.two b with i|i <;> rw [i]
    · exact .inr (.inr (.inr (.inl (by decide))))
    · exact .inr (.inr (.inr (.inr (by decide))))

theorem eligible_of_pair (q : C22ProjectiveRoot) {C : Keys} (hp : HasPair C) :
    Eligible C := by
  obtain ⟨s,t,h⟩ := hp
  obtain ⟨A,B,D,E,G,hb,he,hc⟩ := h.buckets
  have ht : Cut C := he.symm ▸ occupancy_cut hb hc
  exact ht.resolve_right (fun e => no_barred q e ⟨s,t,h⟩)

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
