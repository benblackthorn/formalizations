module

public import RFT31RosterIndependent
public import RFT31RosterTorsion
public import RFT31FurtherResult

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {D : Lists} {ω t : ℂ}

theorem sourcesReady (h : provider D) (hw : IsPrimitiveRoot ω 26) (i : Origin) :
    atPresentation (supplied D i) ω := by
  cases i with
  | inl k => exact actualStart k h.1.1 hw
  | inr j =>
    exact Further.furtherPresentation (D.further j) D.third ω h.1.1 hw
      ⟨h.1.2 j,h.2.2 j⟩

theorem targetsReady (h : provider D) (hw : IsPrimitiveRoot ω 26) (j : Target) :
    allMembers (D.circle j) ω := by
  obtain ⟨f,hf,_,hh⟩ := h.2.1
  obtain ⟨i,rfl⟩ := hf j
  exact members hw (byTracking hw (sourcesReady h hw i) (hh i))

theorem distinguished (hs : sampleGate D) (hi : imageGate D) (hw : IsPrimitiveRoot ω 26) :
    oppositeMembers (D.circle D.opposite) ω := by
  obtain ⟨f,_,he,hh⟩ := hi
  rw [← he]
  exact opposite hw (allTracked hw (actualOpposite hs.1 hw) (hh (.inl 16)))

/-- Apply to the actual named input only after exact source binding.
No table or orbit-completeness claim is manufactured here. -/
theorem fixedShore (L : Lists) (h : provider L) : conclusion L :=
  ⟨unconditioned,torsionAfterMap h.1 h.2.1,fun _ hw =>
    ⟨fun i => members hw (sourcesReady h hw i),targetsReady h hw,
      distinguished h.1 h.2.1 hw⟩⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster
