module

public import Cyc22DigitsLabelCentralFlatJetDuoLens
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

/-- Only polynomial degrees below ten allow this replacement
of the signed sum by a negative-singleton sum. -/
abbrev InkBalance (N : Keys) (d : ℕ) (f : F → F) : Prop :=
  ∀ j ≤ d, (∑ x, fieldInk N x*f x*x^j) = -2*∑ x ∈ N, f x*x^j

theorem ink_one (N : Keys) : InkBalance N 9 (fun _ => 1) := by
  intro j hj
  simpa only [mul_one,one_mul,powerKey,unsignedPower] using signed_key N hj

theorem ink_step {d : ℕ} {f : F → F} (he : InkBalance N (d+1) f) (a : F) :
    InkBalance N d (fun x => f x*(x-a)) := by
  intro j hj
  calc
    _ = (∑ x, fieldInk N x*f x*x^(j+1))-a*∑ x, fieldInk N x*f x*x^j := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_succ]
      ring
    _ = _ := by
      rw [he (j+1) (by omega),he j (by omega)]
      simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_succ]
      ring

theorem ink_four (N : Keys) (u v h k : F) :
    InkBalance N 5 (fourRoot u v h k) := by
  have hs := ink_step (ink_step (ink_step (ink_step (ink_one N) u) v) h) k
  simpa only [one_mul,fourRoot] using hs

/-- Power sum on the selected keys weighted by the four-root polynomial. -/
abbrev singletonMoment (N : Keys) (u v h k : F) (j : ℕ) :=
  ∑ x ∈ N, fourRoot u v h k x*x^j

theorem lens_pow (N : Keys) (u v h k : F) {j : ℕ} (hj : j ≤ 5) :
    lensPow N u v h k j = -2*singletonMoment N u v h k j :=
  ink_four N u v h k j hj

theorem lead_moment (m : Duo u v h k N) (he : Tests y t (duoRate N u v h k)) :
    singletonMoment N u v h k 0 = 0 ∧
      (mean t-mean y)*singletonMoment N u v h k 1 = 0 := by
  have ha := lens_zero m he
  have hb := lens_first m he
  rw [lens_pow N u v h k (by decide : 0 ≤ 5)] at ha
  rw [lens_pow N u v h k (by decide : 1 ≤ 5),mul_left_comm] at hb
  exact ⟨(mul_eq_zero.mp ha).resolve_left (by decide),
    (mul_eq_zero.mp hb).resolve_left (by decide)⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
