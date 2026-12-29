module

public import Cyc22ReverseMirrorParameters

/-! The count is of physical ordered pairs, not chart choices with repeated orientations. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open scoped Classical

attribute [local instance] primeFact

attribute [local irreducible] parameters choices

theorem actual_image (q : C22ProjectiveRoot) :
    parameters.image encode = selected q := by
  ext p
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact (forward q ht).1
  intro hp
  exact ⟨decode p,(recover hp).1,(recover hp).2⟩

theorem symmetric_count (q : C22ProjectiveRoot) :
    (((other q).filter fun p => ¬ 6 < majority p.1).filter
      fun p => symmetricRows p.1).card = 12100 := by
  have hi : Set.InjOn encode (↑parameters : Set Mark) := by
    intro x hx y hy hxy
    exact (forward q hx).2.1.symm.trans
      ((congrArg decode hxy).trans (forward q hy).2.1)
  change (selected q).card = 12100
  rw [← actual_image q,Finset.card_image_of_injOn hi,parameters_size]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
