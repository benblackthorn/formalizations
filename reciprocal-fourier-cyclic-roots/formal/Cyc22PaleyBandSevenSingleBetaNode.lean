module

public import Cyc22PaleyBandSevenSingleBetaCenters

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

namespace Reciprocal

variable (q : C22ProjectiveRoot) {s : F}

theorem node_pair (s j : F) :
    capWave q (j*s)^2 - beta q s j * capWave q (j*s) + 1 = 0 := by
  have hu : capWave q ((-j)*s) * capWave q (j*s) = 1 := by
    rw [← capWave_add,neg_mul,neg_add_cancel,capWave_zero]
  rw [beta]
  linear_combination -hu

theorem node_pair_neg (s j : F) :
    capWave q (-(j*s))^2 - beta q s j * capWave q (-(j*s)) + 1 = 0 := by
  rw [← neg_mul,← beta_neg q s j]
  exact node_pair q s (-j)

/-- The center translation is k+2s. Reversing this sign would not
give the same reciprocal factors. -/
theorem node_product {k : F} (h : k ∈ orbit s) :
    let z := capWave q (k+2*s)
    (z-1)*(z^2-beta q s 1*z+1)*(z^2-beta q s 4*z+1) = 0 := by
  dsimp only
  rcases center_member h with he|he|he|he|he
  · rw [he,capWave_zero,sub_self,zero_mul,zero_mul]
  · have hz := node_pair q s 1
    rw [one_mul] at hz
    rw [he,hz,mul_zero,zero_mul]
  · have hz := node_pair_neg q s 1
    rw [one_mul] at hz
    rw [he,hz,mul_zero,zero_mul]
  · rw [he,node_pair q s 4,mul_zero]
  · rw [he,node_pair_neg q s 4,mul_zero]

theorem node_law (hs : s ≠ 0) {k : F} (h : k ∈ orbit s) :
    let z := capWave q (k+2*s)
    z^5 = axle q s*z^4 - lever q s*z^3 + lever q s*z^2 - axle q s*z + 1 := by
  dsimp only
  rw [axle,lever_id q hs]
  linear_combination node_product q h

end Reciprocal

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
