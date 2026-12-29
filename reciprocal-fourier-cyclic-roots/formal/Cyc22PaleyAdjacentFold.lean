module

public import Cyc22PaleySixFieldCount
public import Cyc22PaleyAdjacentInput

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace AdjFold

variable {q : C22ProjectiveRoot}

theorem remaining (h : Input q) : ThreeAdjacentCounts q := by
  intro m n hs
  rcases hs with hs|hs|hs
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
    exact seven h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
    exact eight h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
    exact nine h

end AdjFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
