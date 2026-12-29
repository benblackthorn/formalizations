module

public import Cyc22DigitsLabelCentralFlatJetConvolution
public import Cyc22DigitsLabelCentralFlatJetWaveInk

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

/-- Dot product of the label triple with three supplied coefficients. -/
abbrev dotAt (y : Labels) (a b c : F) := a*y 0 + b*y 1 + c*y 2

/-- Positive cyclic terms minus the three anticyclic terms,
before any reduction of the integer multiplicities. -/
@[expose] def orbit (y : Labels) (a b c : F) : CoeffRow :=
  spot (dotAt y a b c) + spot (dotAt y b c a) + spot (dotAt y c a b) -
    (spot (dotAt y a c b) + spot (dotAt y c b a) + spot (dotAt y b a c))

theorem orbit_at {R : Type*} [CommRing R] (g : F → R) (y : Labels) (a b c : F) :
    pairWith g (orbit y a b c) =
      g (dotAt y a b c) + g (dotAt y b c a) + g (dotAt y c a b) -
        (g (dotAt y a c b) + g (dotAt y c b a) + g (dotAt y b a c)) := by
  simp only [orbit,map_add,map_sub,pair_spot]

theorem orbit_mass (y : Labels) (a b c : F) : massAt (orbit y a b c) = 0 := by
  rw [massAt,orbit_at,sub_self]

theorem orbit_price (q : C22ProjectiveRoot) (y : Labels) (a b c : F) :
    priceAt q 1 (orbit y a b c) = br (wave q y a) (wave q y b) (wave q y c) := by
  rw [priceAt,orbit_at]
  simp only [dotAt,one_mul,capWave_add,br,wave]
  ring

/-- Convolution of the two label orbits at the same three arguments. -/
abbrev shared (y t : Labels) (a b c : F) : CoeffRow :=
  conv (orbit y a b c) (orbit (-t) a b c)

/-- Convolution of orbits with two shared arguments and different first marks. -/
abbrev crossed (y t : Labels) (u v a b : F) : CoeffRow :=
  conv (orbit y u a b) (orbit (-t) v a b)

/-- Signed sum of the shared convolutions over all ordered triples. -/
@[expose] def signedWhole (N : Keys) (y t : Labels) : CoeffRow :=
  ∑ a, ∑ b, ∑ c, multiple (ink N a * ink N b * ink N c) (shared y t a b c)

/-- Signed sum of crossed convolutions over pairs of field residues. -/
@[expose] def signedBorder (N : Keys) (y t : Labels) (u v : F) : CoeffRow :=
  ∑ a, ∑ b, multiple (ink N a * ink N b) (crossed y t u v a b)

theorem mass_multiple (n : ℤ) (a : CoeffRow) : massAt (multiple n a) = n*massAt a := by
  rw [massAt,multiple_at,Int.cast_id]

theorem price_multiple (q : C22ProjectiveRoot) (n : ℤ) (a : CoeffRow) :
    priceAt q 1 (multiple n a) = (n : ℂ)*priceAt q 1 a :=
  multiple_at _ n a

theorem whole_mass (N : Keys) (y t : Labels) : massAt (signedWhole N y t) = 0 := by
  simp only [signedWhole,map_sum,mass_multiple,shared,mass_conv,orbit_mass,
    mul_zero,Finset.sum_const_zero]

theorem border_mass (N : Keys) (y t : Labels) (u v : F) :
    massAt (signedBorder N y t u v) = 0 := by
  simp only [signedBorder,map_sum,mass_multiple,crossed,mass_conv,orbit_mass,
    mul_zero,Finset.sum_const_zero]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
