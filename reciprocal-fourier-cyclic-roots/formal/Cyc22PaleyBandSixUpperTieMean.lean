module

import Cyc22PaleyBandSixUpperThreeWays
public import Cyc22PaleyBandSixUpperTieInterpolation

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Tied

variable {P N : Keys} {s A B C D u w h r k : F}

/-- Pair of cubic sign relations at the fixed sum three. -/
abbrev Layer (P N : Keys) (u e v : F) :=
  SignedPair P N 3 (e+3*u) (v+3*(u^2+e)) (e-3*u) (v-3*(u^2+e))

theorem separation (sign : SignedPair P N s A B C D) (p : Mono P N u w h r k) :
    ∃ e v, Layer P N u e v ∧ v+u*(u^2+e) ≠ 0 ∧
      w = e-3^2 ∧ r = -u*v-3^2*(u^2+e) := by
  obtain ⟨e,i,a₁,a₂⟩ := Reduce.mean_pair A C
  obtain ⟨v,j,b₁,b₂⟩ := Reduce.mean_pair B D
  subst A C B D
  obtain ⟨w₁,h₁,r₁⟩ := interpolate sign.plus p.plus
  obtain ⟨w₂,h₂,r₂⟩ := interpolate sign.minus p.minus
  have two : (2:F) ≠ 0 := by decide
  have hi : i = s*u := by
    apply mul_left_cancel₀ two
    calc
      _ = (e+i-s*(u+s))-(e-i-(-s)*(u+(-s)))+2*(s*u) := by ring
      _ = _ := by rw [← w₁,← w₂]; ring
  subst i
  have hj : j = s*(u^2+e) := by
    apply mul_left_cancel₀ two
    calc
      _ = ((u+(-s))*(e-s*u)-(v-j))-((u+s)*(e+s*u)-(v+j))+2*(s*(u^2+e)) := by ring
      _ = _ := by rw [← h₂,← h₁]; ring
  subst j
  have hk : k = -s*(v+u*(u^2+e)) := by
    apply mul_left_cancel₀ two
    calc
      _ = (r+k)-(r+(-k)) := by ring
      _ = _ := by rw [r₁,r₂]; ring
  have hu : v+u*(u^2+e) ≠ 0 := fun e' => p.unit (by rw [hk,e',mul_zero])
  have hs := sign.normal.resolve_left (fun ex => p.unit (by rw [hk,ex,neg_zero,zero_mul]))
  subst s
  refine ⟨e,v,sign,hu,?_,?_⟩
  · rw [w₁]
    ring
  · apply mul_left_cancel₀ two
    calc
      _ = (r+k)+(r+(-k)) := by ring
      _ = _ := by rw [r₁,r₂]; ring

/-- Separated layer with initial coefficient identities and a nonzero degree-four coefficient. -/
structure Profile (P N : Keys) (u e v : F) (f : Tape) : Prop where
  sides : Layer P N u e v
  separate : v+u*(u^2+e) ≠ 0
  lead : f 0 4 ≠ 0
  third : f 0 3 = f 0 4*u
  second : f 0 2 = f 0 4*(e-3^2)
  base : f 0 0 = f 0 4*(-u*v-3^2*(u^2+e))

theorem profile {m a b c d : F} {f g : Tape} (sign : SignedPair P N s A B C D)
    (t : FiveLaw P N m a b c d f g) (hl : f 0 4 ≠ 0) : ∃ u e v, Profile P N u e v f := by
  obtain ⟨u,w,h,r,k,p,h₃,h₂,_,h₀⟩ := monic t hl
  obtain ⟨e,v,side,hv,hw,hr⟩ := separation sign p
  rw [hw] at h₂
  rw [hr] at h₀
  exact ⟨u,e,v,side,hv,hl,h₃,h₂,h₀⟩

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
