module

import Cyc22PaleyBandSevenSingleGate
public import Cyc22PaleyBandSevenParityKernel
public import Cyc22PaleyBandSevenSingleShift
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.Rank

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Parity

/-- Labelled statement without Fits. Every step of the specialization
uses the same reindexing of the original determinant at q. -/
theorem full_rank (q : C22ProjectiveRoot) {U V : Shore}
    (hu : U.card = 7) (hv : V.card = 7)
    (du : doubles U = 0) (dv : doubles V = 0) :
    (c22OrderedFourierMinor q U V).rank = 7 := by
  have hm := Matrix.rank_le_card_height (c22OrderedFourierMinor q U V)
  rw [Fintype.card_coe,hu] at hm
  by_contra h
  have hr : (c22OrderedFourierMinor q U V).rank < V.card := by omega
  let e : ↥V ≃ ↥U := Finset.equivOfCardEq (hv.trans hu.symm)
  obtain ⟨w,hw⟩ := has_binary_wave (AlgebraicClosure (ZMod 2))
  apply seven_detects w ((no_repeat du).1.trans hu) ((no_repeat dv).1.trans hv)
  intro l hl
  exact binary_failure w l e dv (det_at_binary e q hr w l (hw l hl))

theorem positive_repeat {q : C22ProjectiveRoot} {U V : Shore}
    (hp : (U,V) ∈ positiveSites q 7 7) :
    doubles U ≠ 0 ∨ doubles V ≠ 0 := by
  obtain ⟨hs,_,hl⟩ := Finset.mem_filter.mp hp
  obtain ⟨hu,hv⟩ : U.card = 7 ∧ V.card = 7 := mem_shape.mp hs
  by_cases h : doubles U = 0
  · right
    intro hd
    rw [loss_sites,full_rank q hu hv h hd] at hl
    change (0 : ℤ) < (U.card : ℤ) - ↑(7 : ℕ) at hl
    omega
  · exact .inl h

theorem shared_row {q : C22ProjectiveRoot} {U V : Shore}
    (hp : (U,V) ∈ positiveSites q 7 7) (hm : majority U = 6) : doubles U = 1 := by
  obtain ⟨_,hd,_⟩ := Single.six_orientation hp hm
  have hz := (positive_repeat hp).resolve_right (fun h => h hd)
  have hu : U.card = 7 := (mem_shape.mp (Finset.mem_filter.mp hp).1).1
  obtain ⟨h₁,_,h₂⟩ := split_numbers U
  omega

open SevenField

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
