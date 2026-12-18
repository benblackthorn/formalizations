module

public import ConductorDescent.Applications.CoverSymmetry
public import ConductorDescent.Applications.CoverAllowance

/-!
# A test at every singleton

At a singleton in the larger table the smaller one has at least
four entries. Count the cross differences, allowing two losses
for each exceptional position.
-/

public section

namespace ConductorDescent.ThinProducts

open DifferenceTests

variable {U V : Finset (ZMod 29)}

theorem Partner.room (h : Partner U V) (hu : U.card = 5) (hv : V.card ≤ 20)
    {d : ZMod 29} (hd : differenceCount U V d = 1) :
    7 ≤ (symmetricPart (interior U V) d).card +
      if (differenceSet U V).card < V.card + 5 then 2 else 0 := by
  obtain ⟨S, T, hs, ht, hp⟩ := h
  have hf : 4 ≤ differenceCount S T d := by have := hp d; omega
  have hn := (many hf).trans (compare _ (interior U V) d)
  split
  · have := exceptions hs ht hu hv hp
    omega
  next hh =>
    rw [Finset.sdiff_eq_empty_iff_subset.mpr (saturated hs ht hu (le_of_not_gt hh) hp),
      Finset.card_empty] at hn
    omega

end ConductorDescent.ThinProducts
