module

public import Cyc22ReverseCycle

/-! Two lifted hole columns and the exact edited minority polynomial. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Polynomial IntegralJet

attribute [local instance] primeFact

/-- Shifted monomial indexed by a product of residues. -/
noncomputable abbrev axis (k e : F) : ℤ[X] := ticket (k*e)

/-- Geometric sum weighted by one plus the opposite shifted monomial. -/
@[expose] noncomputable def cross (k e : F) : ℤ[X] :=
  (1+ticket (-(k*e))) * stairs (k*e)

/-- Square of the geometric sum multiplied by the reverse monomial. -/
@[expose] noncomputable def slack (u : F) : ℤ[X] := stairs u ^ 2 * ticket (-u)

/-- Symmetric polynomial expression with a correction at the selected index. -/
@[expose] noncomputable def edit (k t e : F) : ℤ[X] :=
  let u := k*(t-e)
  let v := ticket u + ticket (-u)
  2*cycle*slack u ^ 2*(v+5) - X^6*(2*(v-2) - if e=t then 1 else 0)

theorem axis_small (k e : F) : atInt (0 : F) (axis k e) = 1 := ticket_small _

theorem cross_small (k e : F) : atInt (0 : F) (cross k e) = 2*k*e := by
  simp only [cross,map_mul,map_add,map_one,ticket_small,stairs_small]
  ring

theorem edit_small (k t e : F) :
    atInt (0 : F) (edit k t e) = 14*k^4*(t-e)^4 := by
  unfold edit slack
  simp only [map_sub,map_mul,map_add,map_pow,map_ofNat,cycle_small,stairs_small,
    ticket_small,variable_at]
  ring

theorem axis_value (q : C22ProjectiveRoot) (k e : F) :
    atInt (gap q) (axis k e) = phase q k e := ticket_value q _

theorem axis_inverse (q : C22ProjectiveRoot) (k e : F) :
    atInt (gap q) (ticket (-(k*e))) = phase q k (-e) := by
  rw [ticket_value,phase,SevenField.FiveSide.chi,mul_neg]

theorem reciprocal (q : C22ProjectiveRoot) (k e : F) :
    phase q k e * phase q k (-e) = 1 := by rw [phase_mul,add_neg_cancel,phase_zero]

theorem cross_value (q : C22ProjectiveRoot) (k e : F) :
    gap q * atInt (gap q) (cross k e) = phase q k e - phase q k (-e) := by
  rw [cross,map_mul,map_add,map_one,axis_inverse,mul_left_comm,stairs_value]
  change (1+phase q k (-e))*(phase q k e - 1) = _
  calc
    _ = phase q k e - phase q k (-e) + (phase q k e * phase q k (-e) - 1) := by ring
    _ = _ := by rw [reciprocal,sub_self,add_zero]

theorem slack_value (q : C22ProjectiveRoot) (k e : F) :
    gap q ^ 2 * atInt (gap q) (slack (k*e)) = echo q k e - 2 := by
  rw [slack,map_mul,map_pow,axis_inverse,← mul_assoc,← mul_pow,stairs_value]
  change (phase q k e - 1)^2 * phase q k (-e) = _
  calc
    _ = echo q k e - 2 + (phase q k e-2)*(phase q k e*phase q k (-e)-1) := by
      unfold echo
      ring
    _ = _ := by rw [reciprocal,sub_self,mul_zero,add_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
