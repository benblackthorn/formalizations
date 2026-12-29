module

import Cyc22BandEightConstantRowsShore
public import Cyc22PaleyBandEightHighNecessary
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  renaming different → apart_neg

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

variable {q : C22ProjectiveRoot} {K : Keys} {h d : F}

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide
  renaming chi → beam

/-- Even wave obtained by summing the two opposite beams. -/
@[expose] def evenPart (q : C22ProjectiveRoot) (h t : F) := beam q h t + beam q (-h) t

theorem beam_inv (q : C22ProjectiveRoot) (h t : F) :
    beam q h t * beam q (-h) t = 1 := by
  rw [beam,beam,← capWave_add,show h*t+(-h)*t=0 by ring,capWave_zero]

theorem beam_double (q : C22ProjectiveRoot) (h t : F) :
    evenPart q (2*h) t = beam q h t ^ 2 + beam q (-h) t ^ 2 := by
  unfold evenPart beam
  rw [pow_two,pow_two,← capWave_add,← capWave_add,show h*t+h*t=2*h*t by ring,
    show -h*t+ -h*t= -(2*h)*t by ring]

theorem even_neg (q : C22ProjectiveRoot) (h t : F) :
    evenPart q h (-t) = evenPart q h t := by
  unfold evenPart beam
  rw [show h*(-t) = -h*t by ring,show -h*(-t) = h*t by ring,add_comm]

/-- Read every one of the three coefficients at its true column.
The high coordinate e is required to be nonzero over C. -/
theorem complete (hh : h ≠ 0) (hd : d ≠ 0) (a b c e : ℂ) (he : e ≠ 0)
    (w : ∀ t ∈ K, a + b*beam q h t + c*beam q (-h) t + e*evenPart q d t = 0) :
    Circuit q K (triple h) (dyad d) := by
  let u : Signal := fun x => if x = 0 then a else if x = h then b else c
  refine ⟨u,e,he,?_⟩
  intro t ht
  have hn : -h ≠ 0 := neg_ne_zero.mpr hh
  have hp : 0 ∉ ({h,-h} : Keys) := by simp [hh.symm,hn.symm]
  rw [triple,Finset.sum_insert hp,
    Finset.sum_insert (by simp [apart_neg hh] : h ∉ ({-h} : Keys)),
    Finset.sum_singleton,dyad,
    Finset.sum_insert (by simp [apart_neg hd] : d ∉ ({-d} : Keys)),
    Finset.sum_singleton,zero_mul,capWave_zero,mul_one]
  have hu := w t ht
  simp only [u,ite_true,ite_eq_right hh,ite_eq_right hn,
    ite_eq_right (apart_neg hh).symm,← add_assoc]
  simpa only [evenPart,beam] using hu

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
