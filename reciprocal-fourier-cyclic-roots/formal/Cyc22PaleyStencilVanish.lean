module

public import Cyc22PaleyFiveFactors
import Mathlib.Algebra.GroupWithZero.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

open Legendre.Kary.Signed.C22PrimeNewton (atValue atValue_X zero_of_two_values)

/-- Keep the three vanishing moments as one consequence of the same
complex interpolation, not three independent tables of coefficients. -/
abbrev OrderMoments (P N T : Keys) : Prop :=
  ∀ t ∈ T, ∀ u ∈ T, ∀ v ∈ T, ∀ k : ℕ, signSum P N (stencil (fun i => i^k) t u v) = 0

theorem moments_of_interpolation (q : C22ProjectiveRoot) {P N T : Keys} {a b : ℂ}
    (he : ∀ t ∈ T, signedWave q P N t = a + b * capWave q t) : OrderMoments P N T :=
  fun _ ht _ hu _ hv k => interpolated_moments q he ht hu hv k

theorem three_forces {P N T : Keys} (h : OrderMoments P N T)
    {t u v : F} (ht : t ∈ T) (hu : u ∈ T) (hv : v ∈ T) (hd : threeVD t u v ≠ 0) :
    shiftedMoment P N 2 = 0 := by
  have he := h t ht u hu v hv 3
  rw [sum_three] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by decide : (3 : F) ≠ 0) hd)

theorem four_forces {P N T : Keys} (h : OrderMoments P N T)
    {t u v : F} (ht : t ∈ T) (hu : u ∈ T) (hv : v ∈ T) (hd : threeVD t u v ≠ 0)
    (he : t+u+v ≠ 0) : shiftedMoment P N 3 = 0 := by
  have hz := h t ht u hu v hv 4
  rw [sum_four] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (mul_ne_zero (by decide : (4 : F) ≠ 0) hd) he)

theorem five_forces {P N T : Keys} (h : OrderMoments P N T)
    {t u v : F} (ht : t ∈ T) (hu : u ∈ T) (hv : v ∈ T) (hd : threeVD t u v ≠ 0)
    (hh : threeH t u v ≠ 0) (h₂ : shiftedMoment P N 2 = 0) (h₃ : shiftedMoment P N 3 = 0) :
    shiftedMoment P N 4 = 0 := by
  have hz := h t ht u hu v hv 5
  rw [sum_five,h₂,h₃,sub_self,mul_zero,add_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (mul_ne_zero (by decide : (5 : F) ≠ 0) hd) hh)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
