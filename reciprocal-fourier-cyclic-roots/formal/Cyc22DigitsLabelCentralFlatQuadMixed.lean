module

public import Cyc22DigitsLabelCentralFlatQuadSignedKernel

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

variable {y t : Quartet} {A B : Signal} {u v r d : F} {N : Keys}
  {l m : Four ℤ} {z : Four ℂ}

/-- Linear combination of row and column perturbations at one degree. -/
abbrev direction (N : Keys) (n : ℕ) (e : TripleJets.Labels) (a b : F) : Grid3 F :=
  fun i j => a * alongT N n e i j + b * alongY N n e i j

/-- Correction vector supported at the last slot with value three. -/
abbrev tilt : TripleJets.Labels := ![0,0,3]

theorem tilt_scale (y : Quartet) (i : Fin 3) :
    tilt1 y i = first4 y * tilt i := by
  fin_cases i <;> simp [tilt1,tilt,mul_comm]

theorem entry_linear (q : C22ProjectiveRoot) (hy : Separated y) (ht : Separated t)
    (N : Keys) :
    atJet (block N y t) 1 = direction N 1 tilt (first4 t) (first4 y) := by
  rw [entry_one q hy ht]
  funext i j
  simp only [Pi.add_apply,direction,alongT,alongY,tilt_scale,mul_assoc]

theorem entry_quiet (q : C22ProjectiveRoot) (hy : Separated y) (ht : Separated t)
    (N : Keys) (h₁ : first4 y = 0) (h₂ : first4 t = 0) :
    atJet (block N y t) 1 = 0 := by
  rw [entry_linear q hy ht,h₁,h₂]
  funext i j
  simp [direction]

theorem entry_two (q : C22ProjectiveRoot) (hy : Separated y) (ht : Separated t)
    (N : Keys) (h₁ : first4 y = 0) (h₂ : first4 t = 0) :
    atJet (block N y t) 2 = direction N 2 tilt2 (second4 t) (second4 y) := by
  funext i j
  rw [atJet,element_jet q hy ht N i j (by decide : 2 ≤ 3)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,
    show 2 - 1 = 1 by rfl,Nat.add_zero,coeff_start hy,coeff_start ht,quiet_first hy h₁,
    quiet_first ht h₂,second_coeff hy h₁,second_coeff ht h₂,direction,alongT,alongY]
  ring

theorem entry_three (q : C22ProjectiveRoot) (hy : Separated y) (ht : Separated t)
    (N : Keys) (h₁ : first4 y = 0) (h₂ : first4 t = 0) :
    atJet (block N y t) 3 = direction N 3 tilt3 (third4 t) (third4 y) := by
  funext i j
  rw [atJet,element_jet q hy ht N i j (by decide : 3 ≤ 3)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,
    show 3 - 1 = 2 by rfl,show 3 - 2 = 1 by rfl,Nat.add_zero,coeff_start hy,coeff_start ht,
    quiet_first hy h₁,quiet_first ht h₂,third_coeff hy h₁,third_coeff ht h₂,
    direction,alongT,alongY]
  ring

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
