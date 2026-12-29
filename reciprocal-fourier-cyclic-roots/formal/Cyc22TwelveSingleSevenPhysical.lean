module

public import Cyc22TwelveSingleSevenPartition

/-! Original ordered branch: the four-point test is both necessary and sufficient; constant column
  parity is not admissible. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

variable {q : C22ProjectiveRoot} {U V : Shore}

theorem physical_iff :
    (U,V) ∈ branch q 7 0 ↔
      U.card = 9 ∧ V.card = 10 ∧ Fits (U,V) ∧ majority U = 7 ∧ doubles V = 0 ∧
      ∃ (r : RowFrame U) (c : Hole V), Four q r.omissions (stamp r c) := by
  constructor
  · intro h
    obtain ⟨hp,hm,hd⟩ := mem_branch.mp h
    obtain ⟨h9,h10,hf,hr,_⟩ := mem_active.mp hp
    obtain ⟨r⟩ := row_frame (U := U) h9 hm
    obtain ⟨c⟩ := one_hole (V := V) h10 hd
    exact ⟨h9,h10,hf,hm,hd,r,c,(original_four q r c).mp hr⟩
  · rintro ⟨h9,h10,hf,hm,hd,r,c,h4⟩
    exact mem_branch.mpr ⟨mem_active.mpr
      ⟨h9,h10,hf,(original_four q r c).mpr h4,show 6 < majority U by omega⟩,hm,hd⟩

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
