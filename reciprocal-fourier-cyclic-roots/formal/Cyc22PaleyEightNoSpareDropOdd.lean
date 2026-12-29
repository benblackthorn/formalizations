module

public import Cyc22PaleyEightNoSpareDropEven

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

variable {q : C22ProjectiveRoot} {U V : Shore} {A B : Signal} {x : F}

theorem drop_odd (p : (U,V) ∈ positiveSites q 8 9)
    (w : On q U V A B) (hx : x ∈ keys U 1) (hz : B x = 0) :
    ∃ L : Shore, L ⊆ U ∧ (L,V) ∈ positiveSites q 7 9 ∧
      majority L = max (keys U 0).card ((keys U 1).card - 1) := by
  let L := pack (keys U 0) ((keys U 1).erase x)
  have h : L ⊆ U := by
    apply recover
    · dsimp only [L]
      rw [pack_even]
    dsimp only [L]
    rw [pack_odd]; exact Finset.erase_subset _ _
  have c : L.card = 7 := by
    dsimp only [L]
    rw [pack_size,Finset.card_erase_of_mem hx]
    have a := key_total U
    have v := (sizes p).1
    have b := Finset.card_pos.mpr (show (keys U 1).Nonempty from ⟨x,hx⟩)
    omega
  have e : On q L V A B := by
    unfold On
    dsimp only [L]
    rw [pack_even,pack_odd]
    refine ⟨w.left,?_,w.plus,w.minus,w.nontrivial⟩
    intro i hi
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hi hz,w.right i hi⟩
  refine ⟨L,h,seven_child p h c e,?_⟩
  rw [← key_majority]
  dsimp only [L]
  rw [pack_even,pack_odd,Finset.card_erase_of_mem hx]

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
