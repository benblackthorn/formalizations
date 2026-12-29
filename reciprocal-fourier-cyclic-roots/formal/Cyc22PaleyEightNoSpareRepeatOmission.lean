module

public import Cyc22PaleyEightNoSpareRepeatAway

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace Repeated

open FiveCut FourCut

/-- Power sum of the selected residues in the repeated-key case. -/
abbrev moment :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide.powers

/-- Exactly four rows of the same five missing rows, in a chosen
order. The omitted label will determine the new mean. -/
structure Omit (Q : Keys) (z : F) (t : Quartet) : Prop where
  five : Q.card = 5
  root : z ∈ Q
  clean : Separated t
  seen : positions t = Q.erase z

variable {Q : Keys} {z : F} {t : Quartet}

theorem omit_one (a : Q.card = 5) (h : z ∈ Q) : ∃ t, Omit Q z t := by
  obtain ⟨t,i,j⟩ := quartet (show (Q.erase z).card = 4 by rw [Finset.card_erase_of_mem h,a])
  exact ⟨t,a,h,i,j⟩

theorem omit_twice (a : Q.card = 5) :
    ∃ z w t u, z ≠ w ∧ Omit Q z t ∧ Omit Q w u := by
  obtain ⟨z,h⟩ := Finset.card_pos.mp (show 0 < Q.card by rw [a]; decide)
  have e : 0 < (Q.erase z).card := by rw [Finset.card_erase_of_mem h,a]; decide
  obtain ⟨w,v⟩ := Finset.card_pos.mp e
  obtain ⟨k,l⟩ := Finset.mem_erase.mp v
  obtain ⟨t,s⟩ := omit_one a h
  obtain ⟨u,r⟩ := omit_one a l
  exact ⟨z,w,t,u,k.symm,s,r⟩

theorem Omit.sub (i : Omit Q z t) : positions t ⊆ Q := by
  rw [i.seen]
  exact Finset.erase_subset _ _

theorem Omit.raw (i : Omit Q z t) (n : ℕ) :
    moment Q n = (∑ r, (slots t r)^n) + z^n := by
  have g : Indexed (slots t) (positions t) := slots_cover t
  have a : (positions t).card = 4 := by
    rw [i.seen,Finset.card_erase_of_mem i.root,i.five]
  rw [moment,SevenField.FiveSide.powers,← Finset.add_sum_erase Q (fun x => x^n) i.root,
      add_comm,← i.seen]
  have l : Finset.univ.image (slots t) = positions t := g
  rw [← l,Finset.sum_image (g.inj a)]

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
