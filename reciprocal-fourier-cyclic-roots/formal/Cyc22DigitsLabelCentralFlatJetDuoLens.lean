module

public import Cyc22DigitsLabelCentralFlatJetDuoRatesHigh
import Mathlib.Algebra.BigOperators.Ring.Finset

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

variable {u v h k : F} {N : Keys} {q : C22ProjectiveRoot}
  {y t : Labels} {A B : Signal}

/-- Quartic with the four marked residues as prescribed roots. -/
abbrev fourRoot (u v h k x : F) := (x-u)*(x-v)*(x-h)*(x-k)

/-- Signed weighted sum with a factor vanishing at the four marks. -/
abbrev lens (N : Keys) (u v h k : F) (f : F → F) :=
  ∑ x, fieldInk N x * fourRoot u v h k x * f x

/-- Weighted lens sum of the nth power. -/
abbrev lensPow (N : Keys) (u v h k : F) (n : ℕ) :=
  lens N u v h k (fun x => x^n)

/-- Rate on two triples sharing their final coordinate. -/
abbrev sliceRate (u v h k : F) (g : Rate) : F → F :=
  fun x => g ![u,v,x] ![h,k,x]

theorem lens_read (m : Duo u v h k N) {g : Rate} (he : duoRate N u v h k g = 0) :
    lens N u v h k (sliceRate u v h k g) = 0 := by
  have hn := mul_ne_zero (sub_ne_zero.mpr m.uv.symm) (sub_ne_zero.mpr m.hk.symm)
  apply mul_left_cancel₀ hn
  rw [mul_zero]
  refine Eq.trans ?_ he
  rw [lens,duoRate,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [vdm,sliceRate,fourRoot]
  ring

theorem lens_zero (m : Duo u v h k N) (he : Tests y t (duoRate N u v h k)) :
    lensPow N u v h k 0 = 0 := by
  have hw := lens_read m (he 0)
  have hg : sliceRate u v h k (test 0 y t) = (fun _ => 1) := rfl
  rw [hg] at hw
  simpa only [lensPow,pow_zero] using hw

theorem duo_phase (y t : Labels) (u v h k a : F) :
    driftPhase y t ![u,v,a] ![h,k,a] =
    mean y*(u+v)-mean t*(h+k)-(mean t-mean y)*a := by
  have e (z x : Labels) : phase z x = mean z * total x := by
    rw [phase,mul_comm (3 : F) (mean z),mul_assoc,mean_read]
  rw [driftPhase,e,e]
  simp [total]
  ring

theorem lens_first (m : Duo u v h k N) (he : Tests y t (duoRate N u v h k)) :
    (mean t-mean y)*lensPow N u v h k 1 = 0 := by
  have ha := lens_zero m he
  have hb := lens_read m (he 1)
  have hg : sliceRate u v h k (test 1 y t) =
      (fun a => driftPhase y t ![u,v,a] ![h,k,a]) := rfl
  rw [hg] at hb
  have hs : lens N u v h k (fun a => driftPhase y t ![u,v,a] ![h,k,a]) =
      (mean y*(u+v)-mean t*(h+k))*lensPow N u v h k 0-
      (mean t-mean y)*lensPow N u v h k 1 := by
    simp only [lensPow,lens,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [duo_phase]
    ring
  rw [hb,ha,mul_zero,zero_sub] at hs
  exact neg_eq_zero.mp hs.symm

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
