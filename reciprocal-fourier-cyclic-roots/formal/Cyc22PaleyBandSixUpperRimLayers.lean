module

import Cyc22ReverseMirrorTests
public import Cyc22PaleyBandSixUpperTieLow

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Rim

open Tied

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → short

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
  renaming test_four → four_cut

variable {P : Keys} {s A t B m a b c d : F} {f g : Tape}

/-- Level-zero tape equations in terms of the four panel parameters. -/
structure Values (f : Tape) (s A t B : F) : Prop where
  base : f 0 0+1 = B*f 0 4
  one : f 0 1 = t*f 0 4
  two : f 0 2 = A*f 0 4
  three : f 0 3 = -s*f 0 4

theorem compare (hp : P.card = 4) (p : Quartic P s A t B)
    (h : FiveLaw P short m a b c d f g) : Values f s A t B := by
  have e := four_cut hp (f 0 0+1-B*f 0 4) (f 0 1-t*f 0 4)
    (f 0 2-A*f 0 4) (f 0 3-(-s*f 0 4)) (by
      intro x hx
      have h₀ := (initial h).1 x hx
      rw [low,p x hx] at h₀
      rw [← h₀]
      ring)
  exact ⟨sub_eq_zero.mp e.1,sub_eq_zero.mp e.2.1,
    sub_eq_zero.mp e.2.2.1,sub_eq_zero.mp e.2.2.2⟩

end Rim

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
