module

public import Cyc22DigitsLabelCentralFlatJetSigns
import Mathlib.Algebra.BigOperators.Ring.Finset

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

/-- The signed row uses the affinely interpolated exponent.
At y=t all signs accumulate on the same residue. -/
@[expose] def colourRow (N : Keys) (y t : F) : CoeffRow :=
  ∑ r, multiple (ink N r) (spot (t+r*(y-t)))

/-- Mixed difference of color rows relative to the initial labels. -/
abbrev crossDiff (N : Keys) (y t : Labels) (i j : Fin 3) : CoeffRow :=
  colourRow N (y i) (t j) - colourRow N (y i) (t 0) -
    colourRow N (y 0) (t j) + colourRow N (y 0) (t 0)

/-- Two-by-two convolution determinant of the mixed differences. -/
abbrev reducedWord (N : Keys) (y t : Labels) : CoeffRow :=
  conv (crossDiff N y t 1 1) (crossDiff N y t 2 2) -
  conv (crossDiff N y t 1 2) (crossDiff N y t 2 1)

theorem colour_mass (N : Keys) (y t : F) :
    massAt (colourRow N y t) = ∑ r, ink N r := by
  simp only [colourRow,map_sum,mass_multiple]
  simp only [massAt,pair_spot,mul_one]

theorem diff_mass (N : Keys) (y t : Labels) (i j : Fin 3) :
    massAt (crossDiff N y t i j) = 0 := by
  simp only [crossDiff,map_sub,map_add,colour_mass]
  ring

theorem reduced_mass (N : Keys) (y t : Labels) :
    massAt (reducedWord N y t) = 0 := by
  simp only [reducedWord,map_sub,mass_conv,diff_mass,zero_mul,sub_self]

variable (q : C22ProjectiveRoot) (N : Keys) (y t : Labels)

/-- Unit-frequency evaluations of the color rows. -/
abbrev unitRow (j : Fin 3) : Vec ℂ :=
  fun i => priceAt q 1 (colourRow N (y i) (t j))

theorem price_colour (Y T : F) :
    priceAt q 1 (colourRow N Y T) =
      ∑ r, dye N r * capWave q (T+r*(Y-T)) := by
  simp only [priceAt,colourRow,map_sum,multiple_at,pair_spot,one_mul,dye]

theorem mixed_slice (j : Fin 3) :
    mixed q N y t j = fun i => wave q (-t) 1 j * unitRow q N y t j i := by
  funext i
  simp only [mixed,rowMix,blend,unitRow,price_colour,Finset.mul_sum,minus_wave]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  change dye N r * capWave q (-(r*t j)) * capWave q (r*y i) = _
  rw [mul_assoc,← capWave_add,mul_left_comm (capWave q (-(1*t j))) (dye N r),
    ← capWave_add,show -(r*t j)+r*y i = -(1*t j)+(t j+r*(y i-t j)) by ring]

theorem wave_ones (z : Labels) : wave q z 0 = ones := by
  funext i
  rw [wave,zero_mul,capWave_zero]

theorem wave_factor :
    wave q (-t) 1 0 * wave q (-t) 1 1 * wave q (-t) 1 2 =
      capWave q (-total t) := by
  simp only [minus_wave,one_mul,← capWave_add]
  congr 1
  unfold total
  ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
