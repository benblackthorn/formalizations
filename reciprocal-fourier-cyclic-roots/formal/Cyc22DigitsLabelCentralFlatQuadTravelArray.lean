module

public import Cyc22DigitsLabelCentralFlatQuadDigitArray
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {x w a₀ d : F} {p : Masks} {b₀ c₀ : Bool} {y t : Quartet} {N : Keys}

/-- Complex signal from a transported coefficient array with a phase adjustment. -/
abbrev castWord (q : C22ProjectiveRoot) (x a w d : F) (X : Array11) : Signal :=
  fun u => priceAt q (d*a) (X ((u-x)/a)) * capWave q (-(w*u))

theorem cast_slot (q : C22ProjectiveRoot) (x w d : F) (ha : a₀ ≠ 0)
    (X : Array11) (u : F) :
    castWord q x a₀ w d X (changeKey x a₀ u) =
      priceAt q (d*a₀) (X u) * capWave q (-(w*changeKey x a₀ u)) := by
  rw [castWord,show (changeKey x a₀ u-x)/a₀ = u by
    rw [changeKey,add_sub_cancel_left,mul_comm,mul_div_cancel_right₀ _ ha]]

theorem cast_at (q : C22ProjectiveRoot) (x w d : F) (ha : a₀ ≠ 0)
    (X : Array11) (s : F) :
    ft q (castWord q x a₀ w d X) (changeKey w d s) =
      priceAt q (d*a₀) (frequency X s) * capWave q (d*s*x) := by
  rw [ft_wave,frequency_price,Finset.sum_mul]
  rw [← Equiv.sum_comp (changeEquiv x ha)
    (fun u => castWord q x a₀ w d X u * capWave q (changeKey w d s*u))]
  refine Finset.sum_congr rfl fun u _ => ?_
  change castWord q x a₀ w d X (changeKey x a₀ u) *
    capWave q (changeKey w d s * changeKey x a₀ u) = _
  rw [cast_slot q x w d ha,mul_assoc,mul_assoc,← capWave_add,← capWave_add]
  have he : -(w*changeKey x a₀ u) + changeKey w d s * changeKey x a₀ u =
      d*a₀*(s*u) + d*s*x := by unfold changeKey; ring
  rw [he]

theorem exact_null (q : C22ProjectiveRoot) {k : F} (hk : k ≠ 0)
    (hv : massAt a = 0) (w : F) :
    priceAt q k a * capWave q w = 0 ↔ a = 0 := by
  rw [mul_eq_zero,or_iff_left (capWave_ne q w)]
  simpa only [map_zero] using
    price_exact q hk (a := a) (b := 0) (hv.trans (map_zero massAt).symm)

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
