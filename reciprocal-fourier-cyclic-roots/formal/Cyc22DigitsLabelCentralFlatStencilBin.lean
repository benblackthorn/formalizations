module

public import Cyc22DigitsLabelCentralFlatOrdinary
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Equality is coefficientwise over the integers. -/
@[expose] def fibreAt (C : Keys) (x : F) : Keys := by
  classical
  exact Finset.univ.filter fun i => stencil C x = stencil C i

theorem at_mem {C : Keys} {x i : F} :
    i ∈ fibreAt C x ↔ stencil C x = stencil C i := by
  classical
  simp only [fibreAt,Finset.mem_filter,Finset.mem_univ,true_and]

/-- Fibre size less two with the indicator of a threshold stencil. -/
@[expose] def readAt (C : Keys) (x : F) : ℕ × ℕ := by
  classical
  exact ((fibreAt C x).card - 2,
    if stencil C x = 0 ∨ stencil C x = secondThreshold then 1 else 0)

variable {u v s t y z : F} {N : Keys}

theorem normalized_level (q : C22ProjectiveRoot) (huv : u ≠ v) (hyz : y ≠ z)
    (N : Keys) (s : F) :
    (level (request q N u v y z) s).image (ruler y z) =
      fibreAt (chart u v N) (ruler y z s) := by
  ext i
  rw [Finset.mem_image,at_mem]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (normalized_eq q huv hyz _ _ _).mp (level_mem.mp hx)
  · intro he
    obtain ⟨x,hx⟩ := (rulerEquiv hyz).surjective i
    change ruler y z x = i at hx
    rw [← hx] at he
    exact ⟨x,level_mem.mpr ((normalized_eq q huv hyz _ _ _).mpr he),hx⟩

theorem normalized_bin (q : C22ProjectiveRoot) (huv : u ≠ v) (hyz : y ≠ z)
    (N : Keys) (s : F) :
    markedBin q N u v y z s = readAt (chart u v N) (ruler y z s) := by
  classical
  have h := congrArg Finset.card (normalized_level q huv hyz N s)
  rw [Finset.card_image_of_injective _ (ruler_inj hyz)] at h
  simp only [markedBin,readAt,h,missingTone,normalized_first q huv hyz,
    normalized_second q huv hyz]

theorem coefficient_gate (q : C22ProjectiveRoot) (b c : Bool) (m : InBand u v N)
    (hst : s ≠ t) (hyz : y ≠ z) :
    (pairedRow b {s,t} {y,z},markedColumn c u v N) ∈ sectorMasks q 1 ↔
      stencil (chart u v N) (ruler y z s) = stencil (chart u v N) (ruler y z t) :=
  (marked_iff q b c m hst hyz).trans (normalized_eq q m.apart hyz N s t)

theorem coefficient_joint {q : C22ProjectiveRoot} (b c : Bool) (m : InBand u v N)
    (hst : s ≠ t) (hyz : y ≠ z)
    (hm : (pairedRow b {s,t} {y,z},markedColumn c u v N) ∈ sectorMasks q 1) :
    Joint q (pairedRow b {s,t} {y,z},markedColumn c u v N) ↔
      readAt (chart u v N) (ruler y z s) = (0,0) ∧
      readAt ((chart u v N).image (fun i => 1-i)) (ruler s t y) = (0,0) := by
  have h := (marked_iff q b c m hst hyz).mp hm
  rw [marked_joint b c m hst hyz h,normalized_bin q m.apart hyz,
    normalized_bin q m.apart.symm hst,chart_compl m.apart]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
