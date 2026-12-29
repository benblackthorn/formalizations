module

public import Cyc22PaleySixFieldChart
public import Cyc22PaleySixFieldScalar
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

theorem lift_X (p d k l : F) : arcs p d (X k l) = X (p+k*d) (l*d) := by
  simp only [arcs,X,Finset.image_insert,Finset.image_singleton]
  rw [show p+(k+4*l)*d = p+k*d+4*(l*d) by ring,
    show p+(k+5*l)*d = p+k*d+5*(l*d) by ring]

theorem lift_Y (p d k l : F) : arcs p d (Y k l) = Y (p+k*d) (l*d) := by
  simp only [arcs,Y,Finset.image_insert,Finset.image_singleton]
  rw [show p+(k+l)*d = p+k*d+l*d by ring,
    show p+(k+2*l)*d = p+k*d+2*(l*d) by ring,
    show p+(k+6*l)*d = p+k*d+6*(l*d) by ring]

theorem cubic_chart {P N : Keys} (hp : P.card = 3) (hn : N.card = 3) (f : Face 4 P N) :
    ∃ k l : F, l ≠ 0 ∧ P = X k l ∧ N = Y k l := by
  obtain ⟨p,d,t,W,u,v,c,hd,ht,hc,he,hg,hw,hu,hy⟩ :=
    chart_face (by decide : 4 ≤ 5) hp f
  simp only [hu rfl,zero_mul,zero_add] at hy
  obtain ⟨rfl,rfl⟩ := cubic_only (W := W) ht hc (by omega) hy
  rw [scalar_targets.2.1,lift_X] at he
  rw [lift_Y] at hg
  exact ⟨p+0*d,9*d,mul_ne_zero (by decide) hd,he,hg⟩

theorem quartic_chart {P N : Keys} (hp : P.card = 3) (hn : N.card = 4) (f : Face 5 P N) :
    ∃ h d : F, d ≠ 0 ∧ P = inner h d ∧ N = outer h d := by
  obtain ⟨p,d,t,W,u,v,c,hd,ht,hc,he,hg,hw,_,hy⟩ :=
    chart_face (by decide : 5 ≤ 5) hp f
  obtain ⟨rfl,rfl⟩ := quartic_only ht hc (hw.trans hn) hy
  rw [scalar_targets.1,inner,compose_arcs] at he
  rw [outer,compose_arcs] at hg
  exact ⟨p+1*d,1*d,mul_ne_zero one_ne_zero hd,he,hg⟩

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
