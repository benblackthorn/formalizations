module

public import Cyc22TwelveSingles

import Cyc22CenteredStrictCut

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

theorem active_seven_geometry {q : C22ProjectiveRoot} {p : Masks}
    (h : p ∈ branch q 7 1) :
    majority p.2 < 9 ∧ SixField.Fault 7 2 (keys p.2 0) (keys p.2 1) := by
  obtain ⟨hp,hm,_⟩ := mem_branch.mp h
  obtain ⟨hu,_,hf,hr,_⟩ := mem_active.mp hp
  have hb := EvenCenter.Upper.strict_physical q p hf hr
  have he := active_fault hp
  rw [hm] at he
  exact ⟨by omega, he⟩

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
