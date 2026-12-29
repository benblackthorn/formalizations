module

public import Cyc22PaleyFourInverse
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem four_oriented {q : C22ProjectiveRoot} {U V : Shore}
    (hu : U.card = 4) (hv : V.card = 4)
    (hm : majority U = 3) (hd : majority V = 2) (hj : doubles V = 0)
    (hr : (c22OrderedFourierMinor q U V).rank < U.card) :
    U ∈ fourRows ∧ V ∈ fourCols := by
  have hu₁ := (key_total U).trans hu
  have hu₂ := (key_majority U).trans hm
  have hv₁ := (key_total V).trans hv
  have hv₂ := (key_majority V).trans hd
  have hp : Disjoint (keys V 0) (keys V 1) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp ((key_inter V).trans hj))
  have hc : (keys V 0).card = 2 := by omega
  have hd' : (keys V 1).card = 2 := by omega
  obtain ⟨A,B,g⟩ := physical_channels hr
  unfold fourRows fourCols
  by_cases he : (keys U 0).card = 3
  · obtain ⟨w,hw⟩ := Finset.card_eq_one.mp
      (show (keys U 1).card = 1 by omega)
    rw [hw] at g
    obtain ⟨⟨i,hi⟩,z,p,h₁,h₂⟩ := four_recover g he hc hd' hp
    refine ⟨Finset.mem_image.mpr ⟨(w,i,false),Finset.mem_univ _,?_⟩,
      Finset.mem_image.mpr ⟨(z,p),Finset.mem_univ _,?_⟩⟩
    · change pack (fourTriple w i) {w} = U
      rw [hi,← hw,pack_keys]
    · change pack (fourWings z p.val.1) (fourWings z p.val.2) = V
      rw [h₁,h₂,pack_keys]
  · obtain ⟨w,hw⟩ := Finset.card_eq_one.mp
      (show (keys U 0).card = 1 by omega)
    rw [hw] at g
    obtain ⟨⟨i,hi⟩,z,p,h₁,h₂⟩ := four_recover g.swap (by omega) hc hd' hp
    refine ⟨Finset.mem_image.mpr ⟨(w,i,true),Finset.mem_univ _,?_⟩,
      Finset.mem_image.mpr ⟨(z,p),Finset.mem_univ _,?_⟩⟩
    · change pack {w} (fourTriple w i) = U
      rw [← hw,hi,pack_keys]
    · change pack (fourWings z p.val.1) (fourWings z p.val.2) = V
      rw [h₁,h₂,pack_keys]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
