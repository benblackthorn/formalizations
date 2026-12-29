module

import Cyc22SixColumnHigh
public import Cyc22BalancedShortModel

/-!
# Identify the shared row with the recovered triple center
-/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
  renaming mod11 → eleven

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {P : Panel} {h : Tab} {r : F}

private theorem fourth {v : ℕ → F} {p t : F} (b : Short P p t)
    (e : ConstantOn P.D (poly v 4)) : v 2-p*v 4 = 0 := by
  obtain ⟨k,hk⟩ := e
  refine (three_small P (v 0-k+t*v 3) (v 1-p*v 3+t*v 4) _ ?_).2
  intro x hx
  calc
    _ = poly v 4 x-k - (v 3+x*v 4)*(x^3+p*x-t) := by rw [poly_4]; ring
    _ = 0 := by rw [hk x hx,b x hx]; ring

theorem place_row (s : Lift P.cut h) (o : Opposite P r) : r = 0 := by
  obtain ⟨t,b⟩ := short_model s o
  have h2 : Vc P h 4 2 = 6*r*(model h).p := by
    change fi 2*J P h (1+1) 2 = _
    rw [fi_2,signed_shift s o 1 2,H52 s o,H42 h,
      Hlow (j := 3) (m := 2) s (by decide), Hlow (j := 2) (m := 2) s (by decide)]
    ring
  have h4 : Vc P h 4 4 = 7*r := by
    change fi 4*J P h (3+1) 0 = _
    rw [fi_4,signed_shift s o 3 0,H7 s o,H6 s,
      Hlow (j := 5) (m := 0) s (by decide), Hlow (j := 4) (m := 0) s (by decide)]
    calc
      _ = 7*r + 11*r := by ring
      _ = _ := by rw [eleven,zero_mul,add_zero]
  have he := fourth b (Vflat s (by decide : 4 ≤ 10))
  rw [h2,h4] at he
  have hp : r*(model h).p = 0 := by
    calc
      _ = -(6*r*(model h).p - (model h).p*(7*r)) := by ring
      _ = _ := by rw [he,neg_zero]
  exact (mul_eq_zero.mp hp).resolve_right (Short.nonzero b)

/-- Stated on the actual labels. The distinct short triple still has to
be recovered; no unproved statement about its relation to C is used here. -/
theorem centered_panel {q : C22ProjectiveRoot} {U V : Shore} (p : (U,V) ∈ balancedOne q) :
    ∃ y k z : F, ∃ ε : Fin 2, ∃ (P : Panel) (h : Tab) (t : F),
      k ≠ 0 ∧ Labels U V P y k z ε ∧ Lift P.cut h ∧ Opposite P 0 ∧
      Short P (model h).p t := by
  obtain ⟨y,k,z,ε,P,h,r,hk,m,s,o⟩ := opposite_panel p
  have hr := place_row s o
  subst r
  obtain ⟨t,b⟩ := short_model s o
  exact ⟨y,k,z,ε,P,h,t,hk,m,s,o,b⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
