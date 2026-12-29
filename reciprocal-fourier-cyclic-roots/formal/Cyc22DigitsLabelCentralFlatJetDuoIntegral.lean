module

import Cyc22DigitsLabelCentralFlatQuadLowPrice
public import Cyc22DigitsLabelCentralFlatJetDuoRibbon

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.QuadJets.Unwind
  renaming low_zero_of_mass_price → coin_zero

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {u v h k : F} {N : Keys} {q : C22ProjectiveRoot}
  {y t : Labels} {A B : Signal}

/-- Convolution of the first orbit with the orbit on the negated second triple. -/
abbrev joinedOrbit (y t : Labels) (u v h k a : F) :=
  conv (orbit y u v a) (orbit (-t) h k a)

/-- Two alternants at the same singleton. The second triple
is negated, the two doubles are not swapped with the holes,
and the integer row has no common cyclotomic offset. -/
@[expose] def signedDuo (N : Keys) (y t : Labels) (u v h k : F) : CoeffRow :=
  ∑ a, multiple (ink N a) (joinedOrbit y t u v h k a)

theorem duo_mass (N : Keys) (y t : Labels) (u v h k : F) :
    massAt (signedDuo N y t u v h k) = 0 := by
  simp only [signedDuo,map_sum,mass_multiple,joinedOrbit,mass_conv,orbit_mass,
    mul_zero,Finset.sum_const_zero]

theorem duo_price (q : C22ProjectiveRoot) (N : Keys) (y t : Labels) (u v h k : F) :
    priceAt q 1 (signedDuo N y t u v h k) =
      br (wave q y u) (wave q y v) (ribbon q N y t h k) := by
  simp only [signedDuo,map_sum,price_multiple,joinedOrbit,price_conv,orbit_price,
    ribbon,third_blend,dye]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem duo_scalar (q : C22ProjectiveRoot) (hy : Clean y) (ht : Clean t)
    (hu : u ≠ v) (hk : h ≠ k) :
    (∃ b, DuoTrace q y t u v h k N b) ↔ signedDuo N y t u v h k = 0 := by
  constructor
  · rintro ⟨b,p⟩
    apply coin_zero q (duo_mass N y t u v h k)
    rw [duo_price]
    exact trace_ribbon ht hk p
  intro he
  have hp := duo_price q N y t u v h k
  rw [he,map_zero] at hp
  exact ⟨_,ribbon_trace hy ht hu hk hp.symm⟩

theorem integral_duo (hy : Clean y) (ht : Clean t) (m : Duo u v h k N)
    (w : DuoAt q y t u v h k N A B) : signedDuo N y t u v h k = 0 :=
  (duo_scalar q hy ht m.uv m.hk).mp ⟨_,from_duo hy ht m w⟩

theorem duo_rank_iff (q : C22ProjectiveRoot) (b c : Bool)
    (hy : Clean y) (ht : Clean t) (m : Duo u v h k N) :
    (c22OrderedFourierMinor q (pairedRow b (Sites t) (Sites y))
      (duoColumn c u v h k N)).rank = 10 ↔ signedDuo N y t u v h k = 0 :=
  (exact_trace q b c hy ht m).trans (duo_scalar q hy ht m.uv m.hk)

theorem duo_read (he : signedDuo N y t u v h k = 0) (j : ℕ) :
    (∑ a, fieldInk N a * sample (joinedOrbit y t u v h k a) j) = 0 := by
  have hs := congrArg (pairWith (fun i : F => i^j)) he
  simp only [signedDuo,map_sum,multiple_at,map_zero] at hs
  exact hs

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
