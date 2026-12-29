module

public import Cyc22PaleyAffineCells
public import Cyc22PaleyRowShadow
public import Cyc22PaleyMutation
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Six residues in the opposite configuration. -/
@[expose] def oppositeX : Keys := {0,1,4,5,7,8}
/-- Eight row positions of the opposite configuration. -/
@[expose] def oppositeU : Shore := {0,1,4,8,11,12,16,18}

theorem paley_opposite_keys :
    keys oppositeU 0 = oppositeX ∧ keys oppositeU 1 = {0,1} ∧
      (oppositeXᶜ : Keys) = {2,3,6,9,10} :=
  ⟨by decide,by decide,by decide⟩

/-- Test the same omitted x at the two fixed minority sites. -/
theorem opposite_coincidence : ∀ x : F, x ∉ oppositeX →
    (0-x ∈ colour false ∧ 1-x ∈ colour true) ∨
    (0-x ∈ colour true ∧ 1-x ∈ colour false) := by decide

theorem seed_coefficient (q : C22ProjectiveRoot) (y x : F) (b : Bool) :
    paleyWord q 0 y false b x * 11 =
      colourValue q false b - spectrum (c22ActualCRTPrimeRoot q)
        (colour false) (colour true) (y-x) := by
  have he := inverse_read q (colour_hole 0 false) y x (colourValue q false b)
  rw [recentre_unshift,recentre_unshift,zero_mul,zero_mul,capWave_zero,
    mul_one,one_mul] at he
  exact he

/-- Sum of two shifted Paley words in the opposite configuration. -/
@[expose] def oppositeA (q : C22ProjectiveRoot) : Signal :=
  paleyWord q 0 0 false false + paleyWord q 0 1 false true

/-- Sum of the unit pulses at zero and one. -/
@[expose] def oppositeB : Signal := unitPulse 0 + unitPulse 1

theorem opposite_support (q : C22ProjectiveRoot) : Within oppositeX (oppositeA q) := by
  intro x hx
  by_contra hn
  apply hx
  apply mul_right_cancel₀ (show (11 : ℂ) ≠ 0 by norm_num)
  rw [oppositeA,Pi.add_apply,add_mul,seed_coefficient,seed_coefficient,zero_mul]
  rcases opposite_coincidence x hn with ⟨h,k⟩|⟨h,k⟩
  · erw [(spectrum_eq_iff q false false _).mpr h,(spectrum_eq_iff q false true _).mpr k]
    ring
  · erw [(spectrum_eq_iff q false true _).mpr h,(spectrum_eq_iff q false false _).mpr k]
    ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
