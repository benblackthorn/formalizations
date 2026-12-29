module

public import Cyc22DigitsLabelCentralFlatQuadSevenPivots

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

/-- Signed relation between the positive and negative projections.
The first vanishing is on doubles. The second tests the precise
dual functionals that vanish on every actual hole. -/
structure Link (sig : F → ℂ) (P Q : F → Row ℂ) (R H : Keys) (w : Row ℂ) : Prop where
  nonzero : w ≠ 0
  active : ∃ z, read w (P z) ≠ 0
  doubles : ∀ r ∈ R, read w (P r) = 0
  holes : ∀ a b c : Row ℂ, (∀ h ∈ H, blade a b c (Q h) = 0) →
    (∑ t, (sig t * read w (P t)) * blade a b c (Q t)) = 0

variable {sig : F → ℂ} {P Q : F → Row ℂ} {R H : Keys} {w : Row ℂ}
  {r s u h k l : F}

theorem Link.single (hp : Link sig P Q R H w) (hr : r ∈ R) (hs : s ∈ R) (hu : u ∈ R)
    (hh : H = {h,k,l}) :
    (∑ x, sig x * (blade (P r) (P s) (P u) (P x) *
      blade (Q h) (Q k) (Q l) (Q x))) = 0 := by
  obtain ⟨z,hz⟩ := hp.active
  have hv := hp.holes (Q h) (Q k) (Q l) (by
    intro v hv
    rw [hh,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact blade_zero _ _ _ _ (by decide : (0 : Fin 4) ≠ 3) rfl
    · exact blade_zero _ _ _ _ (by decide : (1 : Fin 4) ≠ 3) rfl
    exact blade_zero _ _ _ _ (by decide : (2 : Fin 4) ≠ 3) rfl)
  apply mul_left_cancel₀ hz
  rw [mul_zero]
  calc
    _ = blade (P r) (P s) (P u) (P z) *
        (∑ x, (sig x * read w (P x)) * blade (Q h) (Q k) (Q l) (Q x)) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      have et := three_pivot hp.nonzero (hp.doubles r hr) (hp.doubles s hs)
        (hp.doubles u hu) (P z) (P x)
      linear_combination sig x * blade (Q h) (Q k) (Q l) (Q x) * et
    _ = 0 := by rw [hv,mul_zero]

theorem Link.kill_right (hp : Link sig P Q R H w) (hh : H = {h,k}) (x : F) :
    (∑ t, (sig t * read w (P t)) * blade (Q h) (Q k) (Q x) (Q t)) = 0 := by
  apply hp.holes
  intro v hv
  rw [hh,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact blade_zero _ _ _ _ (by decide : (0 : Fin 4) ≠ 3) rfl
  exact blade_zero _ _ _ _ (by decide : (1 : Fin 4) ≠ 3) rfl

theorem Link.kill_left (hp : Link sig P Q R H w) (hh : H = {h,k}) (t : F) :
    (∑ x, (sig x * read w (P x)) * blade (Q h) (Q k) (Q x) (Q t)) = 0 := by
  calc
    _ = -∑ x, (sig x * read w (P x)) * blade (Q h) (Q k) (Q t) (Q x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [blade_flip,mul_neg]
    _ = 0 := by rw [hp.kill_right hh t,neg_zero]

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
