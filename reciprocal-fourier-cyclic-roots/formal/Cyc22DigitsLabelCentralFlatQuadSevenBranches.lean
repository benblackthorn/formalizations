module

public import Cyc22DigitsLabelCentralFlatQuadSevenNeighbour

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

namespace Low

variable {Y T D J : Keys} {q : C22ProjectiveRoot}

theorem bracket_polynomial (D J : Keys) (a b c : F) :
    bracket D J (fun v => a*v^2 + b*v + c) =
      a*bracket D J (fun v => v^2) +
      b*bracket D J id + c*bracket D J (fun _ => 1) := by
  unfold bracket
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [id_eq]
  ring

theorem third_weight (lead : Leading q) (f : Frame Y T D J) (w : Singular q Y T D J)
    (hz : bracket D J id = 0) : bracket D J (fun v => v^2) ≠ 0 := by
  have hn : (nodes D J).card = 3 :=
    (key_sizes f).1.resolve_left (fun h => two_first lead f w h hz)
  obtain ⟨a,b,c,hab,hac,_,hs⟩ := Finset.card_eq_three.mp hn
  have ha : a ∈ nodes D J := by rw [hs]; simp
  let p : F → F := fun v => (v-b)*(v-c)
  have hp : p = (fun v => 1*v^2 + (-(b+c))*v + b*c) := by
    funext v
    dsimp [p]
    ring
  intro e
  have total_zero : bracket D J p = 0 := by
    rw [hp,bracket_polynomial,e,hz,bracket_one lead f w]
    ring
  have aux (x : F) (hx : x ∈ nodes D J) (hxa : x ≠ a) :
      weight (fixed D J) ((nodes D J).erase x) * p x = 0 := by
    simp only [hs,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx.resolve_left hxa with rfl|rfl <;> simp [p]
  unfold bracket at total_zero
  rw [Finset.sum_eq_single_of_mem a ha aux] at total_zero
  have hnz : weight (fixed D J) ((nodes D J).erase a) ≠ 0 :=
    weight_sub_ne (fun _ h => Finset.mem_of_mem_erase h)
  exact mul_ne_zero hnz (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)) total_zero

theorem quadratic_normal (Y T D J : Keys) :
    quadratic Y T D J = fun v =>
      (-5*(spread Y+spread T)+15*(total T-total Y)^2)*v^2 +
      (2*total J*spread Y+2*total D*spread T-30*(total T-total Y)^2*total D)*v +
      quadratic Y T D J 0 := by
  funext v
  unfold quadratic removed
  ring

/-- The zero first-weight row equation, clearing the mean denominators. -/
@[expose] def shift (Y T : Keys) : F :=
  spread Y + spread T - 3*(total T-total Y)^2

theorem free_shift (jet : Jets q) (f : Frame Y T D J) (w : Singular q Y T D J)
    (hz : bracket D J id = 0) : shift Y T = 0 := by
  have e := jet.square f w
  rw [quadratic_normal,bracket_polynomial,hz,bracket_one jet.leading f w] at e
  simp only [mul_zero,add_zero] at e
  have bad : (-5:F)*shift Y T = 0 := by
    rw [show (-5:F)*shift Y T = -5*(spread Y+spread T)+15*(total T-total Y)^2 by
      unfold shift
      ring]
    exact (mul_eq_zero.mp e).resolve_right (third_weight jet.leading f w hz)
  exact (mul_eq_zero.mp bad).resolve_left (by decide)

theorem shift_swap (Y T : Keys) : shift T Y = shift Y T := by
  unfold shift
  ring

theorem branch (jet : Jets q) (f : Frame Y T D J) (w : Singular q Y T D J) :
    (bracket D J id = 0 → shift Y T = 0) ∧
    (bracket D J id ≠ 0 → total Y = total T) :=
  ⟨free_shift jet f w,fun h => (sub_eq_zero.mp
    ((mul_eq_zero.mp (jet.linear f w)).resolve_right h)).symm⟩

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
