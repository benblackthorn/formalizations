module

public import Cyc22DigitsLabelCentralFlatJetSlices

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

/-- Coordinate difference between two vectors relative to their initial entries. -/
abbrev innerPair (x y : Vec ℂ) (i : Fin 3) := y i - x i - y 0 + x 0

theorem contract_border (h x y z : Vec ℂ) :
    border ones h (fun i => h 0*x i) (fun i => h 1*y i) (fun i => h 2*z i) =
      h 0*h 1*h 2 *
        (innerPair x y 1 * innerPair x z 2 - innerPair x z 1 * innerPair x y 2) := by
  unfold border br innerPair ones
  ring

variable (q : C22ProjectiveRoot) (N : Keys) (y t : Labels)

theorem price_diff (i j : Fin 3) :
    priceAt q 1 (crossDiff N y t i j) =
      innerPair (unitRow q N y t 0) (unitRow q N y t j) i := by
  rw [crossDiff,map_add,map_sub,map_sub]

theorem price_border :
    priceAt q 1 (signedBorder N y t 0 1) =
      2 * border (wave q y 0) (wave q (-t) 1)
        (mixed q N y t 0) (mixed q N y t 1) (mixed q N y t 2) := by
  simp only [signedBorder,map_sum,price_multiple,Int.cast_mul,crossed,price_conv,orbit_price]
  exact double_product (dye N) (wave q y) (wave q (-t)) (wave q y 0) (wave q (-t) 1)

theorem price_reduced :
    priceAt q 1 (signedBorder N y t 0 1) =
      2 * (capWave q (-total t)*priceAt q 1 (reducedWord N y t)) := by
  rw [price_border,wave_ones,mixed_slice,mixed_slice,mixed_slice,contract_border,wave_factor]
  simp only [reducedWord,map_sub,price_conv,price_diff]

include q in
/-- Exact integral identity. The first sign is 0, second is 1.
The factor two counts both orders of the free frequencies. -/
theorem reduction :
    signedBorder N y t 0 1 = multiple 2 (conv (spot (-total t)) (reducedWord N y t)) := by
  have hm : massAt (signedBorder N y t 0 1) =
      massAt (multiple 2 (conv (spot (-total t)) (reducedWord N y t))) := by
    rw [border_mass,mass_multiple,mass_conv,reduced_mass,mul_zero,mul_zero]
  apply (price_exact q one_ne_zero hm).mp
  have hp : priceAt q 1 (spot (-total t)) = capWave q (-total t) := by
    rw [priceAt,pair_spot,one_mul]
  rw [price_reduced,price_multiple,price_conv,hp]; norm_num

theorem extract_spot (z : F) (a : CoeffRow) :
    conv (spot z) a z = a 0 := by
  rw [← read_all (conv (spot z) a) z,nested_pair,pair_spot]
  have he : (fun i => spot z (z+i)) = spot 0 := by
    funext i
    have hh : z = z+i ↔ 0 = i := by
      exact ⟨fun e => add_left_cancel ((add_zero z).trans e),fun e => by rw [← e,add_zero]⟩
    simp only [spot,hh]
  rw [he,read_all]

include q in
theorem reduced_read :
    signedBorder N y t 0 1 (-total t) = 2 * reducedWord N y t 0 := by
  rw [reduction q,multiple,extract_spot]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
