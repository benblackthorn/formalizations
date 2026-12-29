module

public import Cyc22PaleyBandSixResidueChannels
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Residues

/-- Field direction one or minus one selected by a Boolean. -/
@[expose] def direction : Bool → F
  | false => 1
  | true => -1

theorem direction_ne : ∀ t, direction t ≠ 0 := by decide

/-- Row origin with two direction and parity choices. -/
abbrev Pool := @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.RowParam
/-- Column origin, radius and two Boolean choices. -/
abbrev Rays := F × Fin 5 × Bool × Bool

/-- Oriented row mask built from residue arcs. -/
@[expose] def row : Pool → Shore
  | (z,t,b) => facing (arcs z (direction t) squares) {z} b

/-- Oriented column mask built from scaled residue arcs. -/
@[expose] def col : Rays → Shore
  | (k,i,b,c) => facing (arcs k (fourRay i) (highs b)) (shorter k (fourRay i)) c

theorem five (z : F) (t : Bool) : (arcs z (direction t) squares).card = 5 := by
  rw [arc_card z (direction_ne t)]; decide

theorem four (k : F) (i : Fin 5) (b : Bool) :
    (arcs k (fourRay i) (highs b)).card = 4 := by
  rw [arc_card k (four_ray_ne i)]
  cases b <;> decide

theorem not_centre (z : F) (t : Bool) : z ∉ arcs z (direction t) squares := by
  intro h
  rw [arcs] at h
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
  have hz : i = 0 := affine_inj z (direction_ne t) (he.trans (by simp))
  exact (by decide : (0:F) ∉ squares) (hz ▸ hi)

theorem arc_inj (z : F) {d : F} (hd : d ≠ 0) : Function.Injective (arcs z d) := by
  intro X Y h
  have hmem (S : Keys) (i : F) : z+i*d ∈ arcs z d S ↔ i ∈ S := by
    constructor
    · intro hi
      rw [arcs] at hi
      obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hi
      exact (affine_inj z hd e) ▸ hj
    · exact arc_mem z d
  ext i
  rw [← hmem X,← hmem Y,h]

theorem side_ne (z : F) : arcs z 1 squares ≠ arcs z (-1) squares := by
  intro h
  have hx := arc_mem z 1 (S := squares) (t := 1) (by decide)
  rw [h,arcs] at hx
  obtain ⟨i,hi,e⟩ := Finset.mem_image.mp hx
  have he := add_left_cancel e
  rw [mul_neg_one,one_mul] at he
  have hz : i = -1 := by simpa only [neg_neg] using congrArg Neg.neg he
  exact (by decide : (-1:F) ∉ squares) (hz ▸ hi)

end Residues

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
