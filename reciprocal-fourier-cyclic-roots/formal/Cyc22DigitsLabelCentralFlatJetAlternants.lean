module

public import Cyc22DigitsLabelCentralFlatJetNoDouble

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {R : Type*} [CommRing R]

/-- Three powers of a common argument at the specified exponents. -/
abbrev powers (i j k : ℕ) (a : R) : Vec R := ![a^i,a^j,a^k]
/-- Alternating determinant of three powers at the three supplied entries. -/
abbrev alt (i j k : ℕ) (x : Vec R) :=
  br (powers i j k (x 0)) (powers i j k (x 1)) (powers i j k (x 2))

theorem zero_alt (x : Vec R) : vdm x = alt 0 1 2 x := by
  simp [vdm,alt,br,powers]
  ring

theorem first_alt (x : Vec R) : vdm x * total x = alt 0 1 3 x := by
  simp [vdm,alt,br,powers,total]
  ring

theorem square_raw (x : Labels) : 3 * sqr x = 3*pw x 2 - total x ^ 2 := by
  calc
    _ = 3*pw x 2 - 6*mean x*total x + 9*(mean x)^2 := by
      unfold sqr pw centred total
      ring
    _ = _ := by rw [← mean_read x]; ring

theorem cube_raw (x : Labels) :
    9 * cub x = 9*pw x 3 - 9*total x*pw x 2 + 2*total x^3 := by
  calc
    _ = 9*pw x 3 - 27*mean x*pw x 2 + 27*(mean x)^2*total x - 27*(mean x)^3 := by
      unfold cub pw centred total
      ring
    _ = _ := by rw [← mean_read x]; ring

theorem square_alt (x : Labels) :
    vdm x * (3 * sqr x) = 2 * (alt 0 1 4 x - 2 * alt 0 2 3 x) := by
  rw [square_raw]
  simp [vdm,alt,br,powers,pw,total]
  ring

theorem cube_alt (x : Labels) :
    vdm x * (9 * cub x) =
      2 * alt 0 1 5 x - 5 * alt 0 2 4 x + 20 * alt 1 2 3 x := by
  rw [cube_raw]
  simp [vdm,alt,br,powers,pw,total]
  ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
