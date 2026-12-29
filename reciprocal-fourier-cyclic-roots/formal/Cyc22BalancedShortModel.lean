module

import Cyc22DigitsLabelCentralFlatFifth
import Cyc22SixColumnHigh
public import Cyc22BalancedLongModel
public import Cyc22BalancedRowShift

/-!
# The seventh long equation and the cubic on the three labelled short sites
-/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
  renaming mod11 → eleven

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {P : Panel} {h : Tab} {r : F}

theorem H52 (s : Lift P.cut h) (o : Opposite P r) :
    H h 5 2 = 7*r*(model h).p := by
  let v := Uc h 7
  let L := model h
  have ht : v 7 = 3*r := by
    change fi 7*H h 7 0 = 3*r
    rw [fi_7,H7 s o,← mul_assoc,show (6:F)*6 = 3 by decide]
  have hv : v 5 - 5*L.p*(3*r) = 0 := by
    refine (six_small P (v 0-L.f*v 6) (v 1-L.c*v 6-L.f*(3*r))
      (v 2-L.b*v 6-L.c*(3*r)) (v 3-L.a*v 6-L.b*(3*r)) (v 4-5*L.p*v 6-L.a*(3*r))
      _ ?_).1
    intro x hx
    have he : L.val x = 0 := model_root s x hx
    calc
      _ = poly v 7 x - L.val x*(v 6+x*(3*r)) := by rw [poly_7,ht,Long.val]; ring
      _ = 0 := by rw [he,zero_mul,sub_zero]; exact Ulow s (by decide) x hx
  change fi 5*H h 5 2 - 5*(model h).p*(3*r) = 0 at hv
  rw [fi_5] at hv
  calc
    _ = 10*(10*H h 5 2) := by rw [← mul_assoc,show (10:F)*10 = 1 by decide,one_mul]
    _ = 7*r*(model h).p + 11*(13*r*(model h).p) := by rw [sub_eq_zero.mp hv]; ring
    _ = _ := by rw [eleven,zero_mul,add_zero]

/-- The letter t denotes a field constant, not the complex root. -/
abbrev Short (P : Panel) (p t : F) : Prop := ∀ x ∈ P.D, x^3+p*x = t

theorem short_model (s : Lift P.cut h) (o : Opposite P r) :
    ∃ t, Short P (model h).p t := by
  obtain ⟨b,hb⟩ := Vflat s (by decide : 3 ≤ 10)
  have h1 : Vc P h 3 1 = 2*(model h).p := by
    change fi 1*J P h (0+1) 2 = _
    rw [fi_1,signed_shift s o 0 2,H42 h,
      Hlow (j := 3) (m := 2) s (by decide),Hlow (j := 2) (m := 2) s (by decide),
      Hlow (j := 1) (m := 2) s (by decide)]
    ring
  have h2 : Vc P h 3 2 = 0 := by
    change fi 2*J P h (1+1) 1 = _
    rw [signed_shift s o 1 1,fifth_missing s,
      Hlow (j := 4) (m := 1) s (by decide), Hlow (j := 3) (m := 1) s (by decide),
      Hlow (j := 2) (m := 1) s (by decide)]
    ring
  have h3 : Vc P h 3 3 = 2 := by
    change fi 3*J P h (2+1) 0 = _
    rw [fi_3,signed_shift s o 2 0,H6 s,Hlow (j := 5) (m := 0) s (by decide),
      Hlow (j := 4) (m := 0) s (by decide),Hlow (j := 3) (m := 0) s (by decide)]
    ring
  refine ⟨6*(b-Vc P h 3 0),?_⟩
  intro x hx
  rw [← hb x hx,poly_3,h1,h2,h3]
  calc
    _ = 12*(x^3+(model h).p*x) := by rw [show (12:F) = 1 by decide,one_mul]
    _ = _ := by ring

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming undo_cube → cube_cancel

theorem Short.nonzero {p t : F} (b : Short P p t) : p ≠ 0 := by
  intro hp
  obtain ⟨x,y,z,he,hxy,_⟩ := three_points _ P.nd
  have h₁ := b x (by rw [he]; simp)
  have h₂ := b y (by rw [he]; simp)
  rw [hp,zero_mul,add_zero] at h₁ h₂
  exact hxy ((cube_cancel x).symm.trans
    ((congrArg (fun i : F => i^7) (h₁.trans h₂.symm)).trans (cube_cancel y)))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
