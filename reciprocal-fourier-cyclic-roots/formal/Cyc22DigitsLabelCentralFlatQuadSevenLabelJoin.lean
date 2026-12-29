module

public import Cyc22DigitsLabelCentralFlatQuadSevenAlong

import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

open Sixth

/-- Reading the four original positions, in their given order.
This does not yet presume the labels are distinct. -/
theorem four_index (a b c d : F) : Indexed ![a,b,c,d] {a,b,c,d} := by
  rw [Indexed,show (Finset.univ : Finset (Fin 4)) = {0,1,2,3} by decide]
  simp only [Finset.image_insert,Finset.image_singleton]; rfl

theorem index_single (a b c x : F) :
    Indexed ![a,b,c,x] (({a,b,c} : Keys) ∪ {x}) := by
  refine Eq.trans (four_index a b c x) ?_
  ext v
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem index_pair (a b x v : F) :
    Indexed ![a,b,x,v] (({a,b} : Keys) ∪ {x,v}) := by
  refine Eq.trans (four_index a b x v) ?_
  ext z
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem additional_sum {R Z : Keys} (h : Disjoint R Z) :
    Low.total (R ∪ Z) - Low.total R = Low.total Z := by
  unfold Low.total
  rw [Finset.sum_union h]
  ring

variable {Y T D J Z : Keys} {x z : Row F}

/-- Physical extras lie outside both fixed sets. Do not identify
the two ordered determinants before their common phase is read. -/
theorem read_labels (q : C22ProjectiveRoot) (f : Frame Y T D J)
    (hz : Z ∈ extras D J) (ix : Indexed x ((J \ D) ∪ Z)) (iz : Indexed z ((D \ J) ∪ Z)) :
    Along (polish Y T D J x z)
      (pairTerm (dataAt Y) (dataAt T) (average T - average Y) D J Z) := by
  obtain ⟨he,hc⟩ := Finset.mem_powersetCard.mp hz
  rw [fixed_sides] at he
  have h₁ : Disjoint (J \ D) Z :=
    Finset.disjoint_left.mpr fun _ hi hj =>
      Finset.mem_compl.mp (he hj) (Finset.mem_union_left _ hi)
  have h₂ : Disjoint (D \ J) Z :=
    Finset.disjoint_left.mpr fun _ hi hj =>
      Finset.mem_compl.mp (he hj) (Finset.mem_union_right _ hi)
  have hi := f.hi
  have ca : ((J \ D) ∪ Z).card = 4 := by
    rw [Finset.card_union_of_disjoint h₁]
    omega
  have cb : ((D \ J) ∪ Z).card = 4 := by
    rw [Finset.card_union_of_disjoint h₂,(frame_sizes f).1]
    omega
  rw [polish,ix.datum_eq ca,iz.datum_eq cb,ix.mass_eq ca,iz.mass_eq cb,
    additional_sum h₁,additional_sum h₂,pairTerm]
  have h := both_phases q (Low.total Z * average Y) (Low.total Z * (-average T))
  rw [show Low.total Z * average Y + Low.total Z * (-average T) =
      -(average T-average Y) * Low.total Z by ring] at h
  exact h.times ((Along.packet _).times (Along.packet _))

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
