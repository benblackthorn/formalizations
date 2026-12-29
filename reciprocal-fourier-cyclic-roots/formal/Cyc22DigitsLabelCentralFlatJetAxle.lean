module

public import Cyc22DigitsLabelCentralFlatJetPlainSupport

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

variable {R : Type*} [CommRing R]

/-- Bilinear, not Hermitian. The order fixes the coefficient signs. -/
@[expose] def axle (x y : Vec R) : Vec R :=
  ![x 1*y 2-x 2*y 1,x 2*y 0-x 0*y 2,x 0*y 1-x 1*y 0]

theorem axle_eval (w x y : Vec R) : act w (axle x y) = br w x y := by
  simp [act,axle,br]
  ring

theorem act_vanish (x : Vec R) : act x 0 = 0 := by simp [act]

theorem act_minus (x y z : Vec R) : act (x-y) z = act x z - act y z := by
  simp only [act,Pi.sub_apply]
  ring

theorem axle_kills (x y : Vec R) : act x (axle x y) = 0 ∧ act y (axle x y) = 0 := by
  rw [axle_eval,axle_eval]
  unfold br
  constructor <;> ring

theorem axle_minors {x y : Vec R} (h : axle x y = 0) (i j : Fin 3) :
    x i * y j = x j * y i := by
  have e₀ : x 1*y 2 = x 2*y 1 := sub_eq_zero.mp (congrFun h 0)
  have e₁ : x 2*y 0 = x 0*y 2 := sub_eq_zero.mp (congrFun h 1)
  have e₂ : x 0*y 1 = x 1*y 0 := sub_eq_zero.mp (congrFun h 2)
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact e₀ | exact e₁ | exact e₂ | exact e₀.symm | exact e₁.symm | exact e₂.symm

theorem populate (l k j x : Vec R) (i : Fin 3) :
    br l k j * x i =
    br x k j*l i + br l x j*k i + br l k x*j i := by
  have idx : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases idx i with rfl | rfl | rfl <;> unfold br <;> ring

theorem axle_parallel {l x : Vec ℂ} (hl : l ≠ 0) :
    axle l x = 0 ↔ ∃ r : ℂ, ∀ i, x i = r * l i := by
  constructor
  · intro e
    obtain ⟨j,hj⟩ : ∃ j, l j ≠ 0 := by
      by_contra hn
      exact hl (funext fun i => not_ne_iff.mp (fun h => hn ⟨i,h⟩))
    refine ⟨x j/l j,fun i => ?_⟩
    apply mul_left_cancel₀ hj
    calc
      _ = l i * x j := axle_minors e j i
      _ = _ := by rw [← mul_assoc,mul_comm (l j) (x j/l j),div_mul_cancel₀ _ hj,mul_comm]
  · rintro ⟨r,hr⟩
    funext i
    fin_cases i <;> simp [axle,hr] <;> ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
