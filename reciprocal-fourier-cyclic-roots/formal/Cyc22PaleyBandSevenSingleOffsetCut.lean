module

public import Cyc22PaleyBandSevenSingleGap

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

theorem gap_of_six {i : Index} (h : aa i = 6) : frameType i = .gap := by
  have hm : ∀ t : Parity.Kind, qa (panel t) = 6 → t = .gap := by
    intro t
    simp only [panel,qa,Parity.Panel.move,Parity.Panel.centre,
      Parity.Panel.total,Parity.Kind.frame]
    cases t <;> decide
  exact hm _ h

theorem offset_sign {i : Index} {K N : Keys} (g : Carrier i K N)
    (hm : weigh i N 0 = 0) (hu : weigh i N 1 = 0) :
    frameType i = .gap ∧ N = centralThree := by
  obtain ⟨h,_,_,hN⟩ :=
    only_offset (panel_signature (frameType i)) g.small g.on_small hm hu
  exact ⟨gap_of_six h,hN⟩

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
