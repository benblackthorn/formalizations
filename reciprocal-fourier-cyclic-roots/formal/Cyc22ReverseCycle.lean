module

public import Cyc22ReverseEcho
public import Cyc22IntegralWave

/-! One integral parameter at the original root, never a change to an independent unit. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Polynomial IntegralJet

attribute [local instance] primeFact

/-- Associated eleventh root minus one. -/
noncomputable abbrev gap (q : C22ProjectiveRoot) : ℂ := capWave q 1 - 1

theorem cast_val (x : F) : (x.val : F) = x := ZMod.natCast_zmod_val x

theorem gap_live (q : C22ProjectiveRoot) : gap q ≠ 0 := by
  intro h
  have a : capWave q 1 = 1 := sub_eq_zero.mp h
  have b (x : F) : capWave q x = 1 := by
    have e := wave_pow q x.val
    rw [cast_val,a,one_pow] at e
    exact e.symm
  have c := capWave_sum q (show (1 : F) ≠ 0 from one_ne_zero)
  simp [b,ZMod.card,show (11 : ℂ) ≠ 0 by norm_num] at c

/-- Symmetric polynomial of degree nine used in the reflected calculation. -/
@[expose] noncomputable def cycle : ℤ[X] :=
  1+5*X+15*X^2+30*X^3+42*X^4+42*X^5+30*X^6+15*X^7+5*X^8+X^9

theorem cycle_identity : X * (11*cycle + X^10) = (X+1)^11 - 1 := by
  unfold cycle
  ring

theorem cycle_small : atInt (0 : F) cycle = 1 := by
  simp [cycle,variable_at]

theorem cycle_price (q : C22ProjectiveRoot) :
    11 * atInt (gap q) cycle = -(gap q)^10 := by
  have h := congrArg (atInt (gap q)) cycle_identity
  have a : gap q + 1 = capWave q 1 := sub_add_cancel _ _
  have b : capWave q 1 ^ 11 = 1 := by
    rw [wave_pow,show ((11 : ℕ) : F) = 0 by decide,capWave_zero]
  simp only [map_mul,map_add,map_pow,map_ofNat,map_sub,map_one,variable_at,a,b,sub_self] at h
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left (gap_live q))

/-- Shifted monomial with exponent given by the residue representative. -/
@[expose] noncomputable def ticket (u : F) : ℤ[X] := (X+1)^u.val

/-- Geometric sum in the shifted variable below the given exponent. -/
@[expose] noncomputable def stairs (u : F) : ℤ[X] :=
  ∑ i ∈ Finset.range u.val, (X+1)^i

theorem ticket_small (u : F) : atInt (0 : F) (ticket u) = 1 := by
  simp [ticket,variable_at]

theorem stairs_small (u : F) : atInt (0 : F) (stairs u) = u := by
  simp [stairs,variable_at]

theorem ticket_value (q : C22ProjectiveRoot) (u : F) :
    atInt (gap q) (ticket u) = capWave q u := by
  rw [ticket,map_pow,map_add,variable_at,map_one,show gap q+1=capWave q 1 by
    exact sub_add_cancel _ _,wave_pow,cast_val]

theorem stairs_ticket (u : F) : X * stairs u = ticket u - 1 := by
  have h (n : ℕ) :
      (X : ℤ[X]) * ∑ i ∈ Finset.range n, (X+1)^i = (X+1)^n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
      ring
  exact h u.val

theorem stairs_value (q : C22ProjectiveRoot) (u : F) :
    gap q * atInt (gap q) (stairs u) = capWave q u - 1 := by
  have h := congrArg (atInt (gap q)) (stairs_ticket u)
  simpa only [map_mul,variable_at,map_sub,ticket_value,map_one] using h

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
