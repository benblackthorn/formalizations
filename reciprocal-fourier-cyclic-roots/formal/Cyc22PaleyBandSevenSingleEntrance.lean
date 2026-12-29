module

public import Cyc22PaleyBandSevenSinglePacket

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

open Polynomial IntegralJet

theorem chart_roots {U V : Shore} {X M N : Keys} {y : F} (g : Chart U V X M N y) :
    (reflectKeys y (Xᶜ)).card = 5 ∧ 0 ∉ reflectKeys y (Xᶜ) ∧ ((M ∪ N)ᶜ).card = 4 := by
  exact ⟨by rw [reflect_card,key_compl,g.size],reflected_nonzero g.shared,
    by rw [key_compl,g.length]⟩

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
