module

import Cyc22DigitsLabelCentralFlatQuadUnwind
import Cyc22SixColumnHigh
public import Cyc22BalancedScale

/-!
# Small inverse factorials and coefficient comparisons below eleven
-/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.QuadJets.Unwind
  renaming unit_fact → fact_ne

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem eval_fi {j : ℕ} (hj : j ≤ 10) (u : F)
    (hu : u * (j.factorial : F) = 1) : fi j = u := by
  apply mul_right_cancel₀ (fact_ne hj)
  rw [fi,inv_mul_cancel₀ (fact_ne hj),hu]

theorem fi_1 : fi 1 = 1 := eval_fi (by decide) 1 (by decide)
theorem fi_2 : fi 2 = 6 := eval_fi (by decide) 6 (by decide)
theorem fi_3 : fi 3 = 2 := eval_fi (by decide) 2 (by decide)
theorem fi_4 : fi 4 = 6 := eval_fi (by decide) 6 (by decide)
theorem fi_5 : fi 5 = 10 := eval_fi (by decide) 10 (by decide)
theorem fi_6 : fi 6 = 9 := eval_fi (by decide) 9 (by decide)
theorem fi_7 : fi 7 = 6 := eval_fi (by decide) 6 (by decide)
theorem fi_8 : fi 8 = 9 := eval_fi (by decide) 9 (by decide)
theorem fi_10 : fi 10 = 10 := eval_fi (by decide) 10 (by decide)

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
  renaming mod11 → eleven

theorem three_small (P : Panel) (a b c : F)
    (h : ∀ x ∈ P.D, a+x*b+x^2*c = 0) : b = 0 ∧ c = 0 := by
  let v : ℕ → F := fun j => ([c,b,a] : List F).getD j 0
  have e : ∀ j < 3, v j = 0 := by
    apply nest_zero 3 (T := P.D) P.nd.ge
    intro x hx
    change a+x*(b+x*(c+x*0)) = 0
    calc
      _ = a+x*b+x^2*c := by ring
      _ = 0 := h x hx
  exact ⟨e 1 (by decide),e 0 (by decide)⟩

theorem six_small (P : Panel) (a b c d e f : F)
    (h : ∀ x ∈ P.C, a+x*b+x^2*c+x^3*d+x^4*e+x^5*f = 0) :
    f = 0 ∧ e = 0 ∧ d = 0 ∧ c = 0 ∧ b = 0 := by
  let v : ℕ → F := fun j => ([f,e,d,c,b,a] : List F).getD j 0
  have hs : ∀ j < 6, v j = 0 := by
    apply nest_zero 6 (T := P.C) P.nc.ge
    intro x hx
    change a+x*(b+x*(c+x*(d+x*(e+x*(f+x*0))))) = 0
    calc
      _ = a+x*b+x^2*c+x^3*d+x^4*e+x^5*f := by ring
      _ = 0 := h x hx
  exact ⟨hs 0 (by decide),hs 1 (by decide),hs 2 (by decide),hs 3 (by decide),
    hs 4 (by decide)⟩

theorem poly_zero (v : ℕ → F) (x : F) : poly v 0 x = v 0 := by simp [poly]

theorem poly_succ (v : ℕ → F) (n : ℕ) (x : F) :
    poly v (n+1) x = poly v n x + x^(n+1)*v (n+1) := by
  rw [poly,Finset.sum_range_succ]; rfl

theorem poly_3 (v : ℕ → F) (x : F) :
    poly v 3 x = v 0 + x*v 1 + x^2*v 2 + x^3*v 3 := by
  rw [poly_succ v 2,poly_succ v 1,poly_succ v 0,poly_zero,pow_one]

theorem poly_4 (v : ℕ → F) (x : F) :
    poly v 4 x = v 0 + x*v 1 + x^2*v 2 + x^3*v 3 +
      x^4*v 4 := by
  rw [poly_succ v 3,poly_succ v 2,poly_succ v 1,poly_succ v 0,poly_zero,pow_one]

theorem poly_5 (v : ℕ → F) (x : F) :
    poly v 5 x = v 0 + x*v 1 + x^2*v 2 + x^3*v 3 +
      x^4*v 4 + x^5*v 5 := by
  rw [poly_succ v 4,poly_succ v 3,poly_succ v 2,poly_succ v 1,
    poly_succ v 0,poly_zero,pow_one]

theorem poly_6 (v : ℕ → F) (x : F) :
    poly v 6 x = v 0 + x*v 1 + x^2*v 2 + x^3*v 3 +
      x^4*v 4 + x^5*v 5 + x^6*v 6 := by
  rw [poly_succ v 5,poly_succ v 4,poly_succ v 3,poly_succ v 2,
    poly_succ v 1,poly_succ v 0,poly_zero,pow_one]

theorem poly_7 (v : ℕ → F) (x : F) :
    poly v 7 x = v 0 + x*v 1 + x^2*v 2 + x^3*v 3 +
      x^4*v 4 + x^5*v 5 + x^6*v 6 + x^7*v 7 := by
  rw [poly_succ v 6,poly_succ v 5,poly_succ v 4,poly_succ v 3,
    poly_succ v 2,poly_succ v 1,poly_succ v 0,poly_zero,pow_one]

theorem poly_8 (v : ℕ → F) (x : F) :
    poly v 8 x = v 0 + x*v 1 + x^2*v 2 + x^3*v 3 +
      x^4*v 4 + x^5*v 5 + x^6*v 6 + x^7*v 7 + x^8*v 8 := by
  rw [poly_succ v 7,poly_succ v 6,poly_succ v 5,poly_succ v 4,
    poly_succ v 3,poly_succ v 2,poly_succ v 1,poly_succ v 0,poly_zero,pow_one]

theorem poly_10 (v : ℕ → F) (x : F) :
    poly v 10 x = v 0 + x*v 1 + x^2*v 2 + x^3*v 3 +
      x^4*v 4 + x^5*v 5 + x^6*v 6 + x^7*v 7 + x^8*v 8 + x^9*v 9 + x^10*v 10 := by
  rw [poly_succ v 9,poly_succ v 8,poly_succ v 7,poly_succ v 6,
    poly_succ v 5,poly_succ v 4,poly_succ v 3,poly_succ v 2,
    poly_succ v 1,poly_succ v 0,poly_zero,pow_one]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
