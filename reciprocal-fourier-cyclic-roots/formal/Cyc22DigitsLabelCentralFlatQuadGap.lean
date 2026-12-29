module

import Cyc22DigitsLabelCentralFlatQuadLowPrice
public import Cyc22DigitsLabelCentralFlatQuadPhaseRows

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.QuadJets.Unwind
  renaming low_zero_of_mass_price → coin_zero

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

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

variable {u k : F} {τ : ℂ} {b c : Bool} {U V : Shore} {N : Keys}

variable {l m : Four ℤ} {δ ν : F} {α β : ℂ}

/-- Existence of a point where the six-arrow combination is nonzero. -/
abbrev LitGap (t : Quartet) (l m : Four ℤ) := ∃ x, sixArrows t l m (-1) 1 x ≠ 0

theorem first_gap (q : C22ProjectiveRoot) (hg : LitGap t l m) :
    contrast q t l m (-1) 1 ≠ 0 := by
  rintro hh
  obtain ⟨x,hx⟩ := hg
  have ht := coin_zero q (arrow_mass t l m (-1) 1) (by rw [arrow_price,one_mul,one_mul,hh])
  exact hx (congrFun ht x)

theorem gap_any (q : C22ProjectiveRoot) (hg : LitGap t l m) (hd : δ ≠ 0) :
    contrast q t l m (-δ) δ ≠ 0 := by
  intro h
  have he := contrast_move (inv_ne_zero hd) h
  rw [mul_neg,inv_mul_cancel₀ hd] at he
  exact first_gap q hg he

theorem shifted_eval (q : C22ProjectiveRoot) (r a : F) (t : Quartet)
    (l : Four ℤ) (δ : F) :
    evaluate4 q (shift4 r a t) l δ =
      capWave q (δ*r) * evaluate4 q t l (a*δ) := by
  have hh (x : F) :
      capWave q (δ * changeKey r a x) = capWave q (δ*r) * capWave q (a*δ*x) := by
    rw [show δ * changeKey r a x = δ*r + a*δ*x by unfold changeKey; ring,capWave_add]
  simp only [evaluate4,changeThree,wave4,wave,act,hh]
  ring

theorem shifted_gap (q : C22ProjectiveRoot) (r : F) (ha : a ≠ 0) (hg : LitGap t l m)
    (hd : δ ≠ 0) : contrast q (shift4 r a t) l m (-δ) δ ≠ 0 := by
  have hh : contrast q (shift4 r a t) l m (-δ) δ =
      (capWave q (-δ*r) * capWave q (δ*r)) * contrast q t l m (-(a*δ)) (a*δ) := by
    simp only [contrast,shifted_eval,mul_neg]
    ring
  rw [hh]
  exact mul_ne_zero (mul_ne_zero (capWave_ne _ _) (capWave_ne _ _))
    (gap_any q hg (mul_ne_zero ha hd))

theorem first_live (ht : Separated t) (hg : contrast q t l m (-δ) δ ≠ 0)
    (hv : v ≠ 0) : evaluate4 q t l v ≠ 0 := by
  intro he
  have hz := phase_four ht hv (lift_steady q l) he
  apply hg
  unfold contrast evaluate4
  rw [hz]
  simp [wave4,act]

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
