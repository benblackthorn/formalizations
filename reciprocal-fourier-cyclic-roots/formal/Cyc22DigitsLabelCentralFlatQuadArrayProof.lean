module

public import Cyc22DigitsLabelCentralFlatQuadDirectB
public import Cyc22DigitsLabelCentralFlatQuadDirectC
public import Cyc22DigitsLabelCentralFlatQuadPairedB
public import Cyc22DigitsLabelCentralFlatQuadPairedC

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {x w a₀ d : F} {p : Masks} {b₀ c₀ : Bool} {y t : Quartet} {N : Keys}

/-- Existence of witnesses in both orientations of the wide and first quartets. -/
abbrev SignalPair (N : Keys) :=
  (∃ X Y, Witness X Y (cloud 0) wide (-1) 1 N {3}) ∧
  (∃ X Y, Witness X Y wide (cloud 0) 1 (-1) N ∅)

theorem paired_witness (hs : N = flags 3 ∨ N = flags 4) : SignalPair N := by
  rcases hs with rfl|rfl
  · exact ⟨⟨_,_,directBProof⟩,⟨_,_,pairedBProof⟩⟩
  exact ⟨⟨_,_,directCProof⟩,⟨_,_,pairedCProof⟩⟩

theorem anchored_size (hs : N = flags 3 ∨ N = flags 4) :
    (dark (-1) N ∪ ({3} : Keys)).card = 6 ∧ (dark 1 N ∪ (∅ : Keys)).card = 5 := by
  rcases hs with rfl|rfl <;> decide

theorem anchored_read (q : C22ProjectiveRoot) (b c : Bool)
    (x w : F) (ha : a₀ ≠ 0) (hd : d ≠ 0) (hs : N = flags 3 ∨ N = flags 4) :
    let p := display b c x a₀ w d N (cloud 0) wide
    p ∈ sectorMasks q 6 ∧ other p ∈ sectorMasks q 6 ∧
    lineBin q p = (0,1) ∧ lineBin q (other p) = (0,0) := by
  obtain ⟨⟨X,Y,h⟩,⟨X',Y',h'⟩⟩ := paired_witness hs
  have ho := face_sign (N := N) (y := cloud 0) (t := wide)
    (.inr (.inr ⟨hs,.inl ⟨rfl,rfl⟩⟩))
  have hw := (face_clean (N := N) (y := cloud 0) (t := wide)
    (.inr (.inr ⟨hs,.inl ⟨rfl,rfl⟩⟩))).2
  obtain ⟨hh,hc⟩ := h.actual q b c x w ha hd (cloud_clean 0) hw
    ⟨by decide,ho.2.1,ho.2.2.1⟩ ho.1
  obtain ⟨hh',hc'⟩ := h'.actual q (!b) (!c) x w ha hd hw (cloud_clean 0)
    ⟨by decide,ho.2.2.1,ho.2.1⟩ ho.1
  rw [(anchored_size hs).1] at hc
  rw [(anchored_size hs).2] at hc'
  let p := placeFrame b c x a₀ w d (cloud 0) wide (-1) 1 N
  change p ∈ sectorMasks q 6 ∧ other p ∈ sectorMasks q 6 ∧
    lineBin q p = (0,1) ∧ lineBin q (other p) = (0,0)
  unfold p
  rw [swap_frame]
  exact ⟨hh,hh',hc,hc'⟩

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
