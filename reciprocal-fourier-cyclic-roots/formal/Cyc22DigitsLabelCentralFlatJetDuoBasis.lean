module

public import Cyc22DigitsLabelCentralFlatJetDuoConverseM
public import Cyc22DigitsLabelCentralFlatJetDuoConverseA
public import Cyc22DigitsLabelCentralFlatJetDuoConverseB

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → poles

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

theorem basis_silent (w : Fin 3) : (basisPlate w).Silent := by
  fin_cases w
  · exact silentM
  · exact silentA
  exact silentB

/-- Choice of three basis configurations and a reflection bit. -/
abbrev Tag := Fin 3 × Bool
/-- Basis configuration in the orientation indicated by the tag. -/
abbrev tagged (w : Tag) : DuoPlate :=
  if w.2 then (basisPlate w.1).mirror else basisPlate w.1

theorem tagged_clean (w : Tag) : (tagged w).Cleanly := by
  unfold tagged
  split
  · exact (basis_clean _).mirror
  exact basis_clean _

theorem tagged_silent (q : C22ProjectiveRoot) (w : Tag) : (tagged w).Silent := by
  unfold tagged
  split
  · exact (mirror_silent q (basis_clean _)).mpr (basis_silent _)
  exact basis_silent _

theorem tagged_negative (w : Tag) : (tagged w).N = poles := by
  unfold tagged
  split <;> exact basis_negative _

theorem physical {p : Masks} :
    p ∈ sectorMasks q 3 ↔
      ∃ (w : Tag) (b c : Bool) (s a r d : F), a ≠ 0 ∧ d ≠ 0 ∧
        ((tagged w).travel s a r d).face b c = p := by
  constructor
  · intro hp
    obtain ⟨b,c,w,X,hx,rfl⟩ := necessary hp
    have hu : ∃ l : Tag, Covered X (tagged l) := by
      rcases hx with h|h
      · exact ⟨(w,false),h⟩
      exact ⟨(w,true),h.mirror⟩
    obtain ⟨l,s,a,r,d,ha,hd,hs⟩ := hu
    exact ⟨l,b,c,s,a,r,d,ha,hd,(hs.place b c).symm⟩
  rintro ⟨w,b,c,s,a,r,d,ha,hd,rfl⟩
  apply (gate q b c ((tagged_clean w).travel s ha r hd) 3).mpr
  exact ⟨(travel_silent _ s ha r hd).mpr (tagged_silent q w),
    by rw [travel_size _ _ _ _ hd,tagged_negative]; decide⟩

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
