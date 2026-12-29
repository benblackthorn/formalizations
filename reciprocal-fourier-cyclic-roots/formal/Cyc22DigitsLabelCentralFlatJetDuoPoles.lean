module

public import Cyc22DigitsLabelCentralFlatJetDuoCentreFour

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → poles

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

/-- One plus the product of the two marks. -/
abbrev coeff (u v : F) := 1+u*v
/-- Middle coefficient expression in the sum and second parameter. -/
abbrev mid (s a : F) := -3*s^2-2*a-1
/-- Bend coefficient expression involving the squared sum. -/
abbrev bend (s a : F) := 2*a-3-4*s^2

theorem pole_plus (u v h k : F) :
    fourRoot u v h k 1 = (coeff u v-(u+v))*(coeff h k-(h+k)) := by
  unfold fourRoot coeff
  ring

theorem pole_minus (u v h k : F) :
    fourRoot u v h k (-1) = (coeff u v+(u+v))*(coeff h k+(h+k)) := by
  unfold fourRoot coeff
  ring

theorem pole_guard (m : Duo u v h k poles) :
    coeff u v ≠ u+v ∧ coeff u v ≠ -(u+v) ∧
    coeff h k ≠ h+k ∧ coeff h k ≠ -(h+k) := by
  have hp := m.weight (show (1 : F) ∈ poles by decide)
  have hm := m.weight (show (-1 : F) ∈ poles by decide)
  rw [pole_plus] at hp
  rw [pole_minus] at hm
  exact ⟨fun e => hp (by rw [e,sub_self,zero_mul]),
    fun e => hm (by rw [e,neg_add_cancel,zero_mul]),
    fun e => hp (by rw [e,sub_self,mul_zero]),
    fun e => hm (by rw [e,neg_add_cancel,mul_zero])⟩

theorem pole_sum (he : singletonMoment poles u v h k 0 = 0) :
    fourRoot u v h k 1+fourRoot u v h k (-1) = 0 := by
  simpa only [singletonMoment,poles,Finset.sum_pair (by decide : (1 : F) ≠ -1),
    pow_zero,mul_one] using he

theorem pole_product (he : singletonMoment poles u v h k 0 = 0) :
    coeff u v*coeff h k = -((u+v)*(h+k)) := by
  apply eq_neg_of_add_eq_zero_left
  apply mul_left_cancel₀ (by decide : (2 : F) ≠ 0)
  calc
    _ = fourRoot u v h k 1+fourRoot u v h k (-1) := by rw [pole_plus,pole_minus]; ring
    _ = _ := by rw [pole_sum he,mul_zero]

theorem pole_identity (m : Duo u v h k poles)
    (he : singletonMoment poles u v h k 0 = 0)
    {f : F → F} (hn : Narrow poles u v h k f) (hl : lens poles u v h k f = 0) :
    f 1 = f (-1) := by
  have hx := hn.zero hl
  rw [poles,Finset.sum_pair (by decide : (1 : F) ≠ -1),
    eq_neg_of_add_eq_zero_right (pole_sum he)] at hx
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (m.weight (show (1 : F) ∈ poles by decide))
  rw [mul_zero,mul_sub,sub_eq_add_neg,← neg_mul]
  exact hx

theorem read_plus (Q u v : F) :
    portion Q u v 1 = Q*mid (u+v) (coeff u v) - 8*(Q*(u+v)) := by
  unfold portion squareArc qArc mid coeff
  ring

theorem read_minus (Q u v : F) :
    portion Q u v (-1) = Q*mid (u+v) (coeff u v) + 8*(Q*(u+v)) := by
  unfold portion squareArc qArc mid coeff
  ring

theorem read_bend (U u v : F) :
    third U u v 1 - third U u v (-1) = 2*(U*bend (u+v) (coeff u v)) := by
  unfold third cubeArc uArc bend coeff
  ring

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
