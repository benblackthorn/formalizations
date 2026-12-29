module

public import Cyc22PaleyBandEightTieNewton
import Mathlib.Algebra.Polynomial.Eval.Defs

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

open Polynomial

open BandSeven.Parity

variable {h : Three} {n c : Panel} {s a v w r f g k : F}

theorem weighted_quotient (d : Split n c s a v w r f g)
    (hs : h.total = 0) (hd : Disjoint h.sites n.points)
    (hc : c.points = (h.sites ∪ n.points)ᶜ)
    (h₀ : tide h n.points 0 = 0) (h₂ : tide h n.points 2 = 0)
    (hk : tide h n.points 3 = k*tide h n.points 1) (x : F) (hx : x ∈ n.points) :
    let u := tide h n.points 1
    2*u*(s*k+r)*x^3 + 2*u*(s*w-v*k-g)*x^2 +
      2*u*(r*(a+k)-s*f-v*w)*x + (2*u*(-g*(a+k)+v*f)+1) = 0 := by
  have he := inverse_at hs hd hc h₀ hx
  rw [numerator,poly2,h₂,hk,d.ns,d.na,marker_four,d.cs,d.ca,d.cb,d.cc] at he
  simp only [poly4,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at he
  have ha := quartic n hx
  rw [d.ns,d.na,d.nb,d.nc] at ha
  dsimp only
  linear_combination he - tide h n.points 1 * (x^2+s*x+a-v+k) * ha

private theorem four_all {A B D E : F}
    (h : ∀ t ∈ n.points, A*t^3+B*t^2+D*t+E = 0) :
    A = 0 ∧ B = 0 ∧ D = 0 ∧ E = 0 := by
  obtain ⟨ha,hb⟩ := quartic_comparison n h
  subst A
  subst B
  have hu := h n.a ((n.mem n.a).mpr (.inl rfl))
  have hv := h n.b ((n.mem n.b).mpr (.inr (.inl rfl)))
  have hd : D = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr n.ab)
    linear_combination hu - hv
  exact ⟨rfl,rfl,hd,by rw [hd] at hu; linear_combination hu⟩

theorem joint_residue (d : Split n c s a v w r f g)
    (hs : h.total = 0) (hd : Disjoint h.sites n.points)
    (hc : c.points = (h.sites ∪ n.points)ᶜ)
    (h₀ : tide h n.points 0 = 0) (h₁ : tide h n.points 1 ≠ 0)
    (h₂ : tide h n.points 2 = 0) (hk : tide h n.points 3 = k*tide h n.points 1) :
    Residues s a v w r f g k := by
  have hn := mul_ne_zero (show (2:F) ≠ 0 by decide) h₁
  obtain ⟨ha,hb,hl,hm⟩ := four_all (n := n) (weighted_quotient d hs hd hc h₀ h₂ hk)
  have hg := (mul_eq_zero.mp hb).resolve_left hn
  refine ⟨(mul_eq_zero.mp ha).resolve_left hn,?_,(mul_eq_zero.mp hl).resolve_left hn,?_⟩
  · linear_combination -hg
  · intro he
    rw [he,mul_zero,zero_add] at hm
    exact one_ne_zero hm

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
