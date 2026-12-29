module

public import Cyc22DigitsLabelCentralFlatJetDuoThree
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

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

/-- Normalization here puts the two doubles at ±1, not
the negative singletons. Every member of N is off both
doubles and both holes. -/
abbrev raw (N : Keys) (h k : F) (j : ℕ) := singletonMoment N 1 (-1) h k j

/-- Weighted sum with roots at the unit poles and two gap sites. -/
abbrev residue (N : Keys) (h k : F) (f : F → F) :=
  ∑ x ∈ N, fourRoot 1 (-1) h k x*f x

theorem collect (N : Keys) (h k C₀ C₁ C₂ C₃ C₄ : F) :
    residue N h k (fun x => C₀+C₁*x+C₂*x^2+C₃*x^3+C₄*x^4) =
      C₀*raw N h k 0+C₁*raw N h k 1+C₂*raw N h k 2+C₃*raw N h k 3+C₄*raw N h k 4 := by
  simp only [residue,raw,singletonMoment,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Three field coefficients determining a candidate slope. -/
structure Slope where
  /-- Proportionality factor for the second raw moment. -/
  beta : F
  /-- Proportionality factor for the third raw moment. -/
  gamma : F
  /-- Proportionality factor for the fourth raw moment. -/
  delta : F

/-- Cubic determinant expression in the three slope coefficients. -/
abbrev Slope.det (g : Slope) := g.delta-2*g.beta*g.gamma+g.beta^3
/-- Monic quadratic denominator of the rational key. -/
abbrev Slope.pol (g : Slope) (x : F) := x^2-g.beta*x+g.beta^2-g.gamma
/-- Shifted residue minus the ratio of the determinant to the quadratic. -/
abbrev Slope.key (g : Slope) (x : F) := x+g.beta-fastRatio g.det (g.pol x)

/-- Zeroth moment zero with moments two through four proportional to the first. -/
structure Slope.Exact (g : Slope) (N : Keys) (h k : F) : Prop where
  base : raw N h k 0 = 0
  second : raw N h k 2 = g.beta*raw N h k 1
  third : raw N h k 3 = g.gamma*raw N h k 1
  fourth : raw N h k 4 = g.delta*raw N h k 1

variable {g : Slope}

theorem Slope.Exact.quadratic (e : g.Exact N h k) (a b : F) :
    residue N h k (fun x => (x-a)*(x-b)) = (g.beta-a-b)*raw N h k 1 := by
  have hq : (fun x : F => (x-a)*(x-b)) =
      fun x => a*b+(-(a+b))*x+1*x^2+0*x^3+0*x^4 := by funext x; ring
  rw [hq,collect,e.base,e.second]
  ring

theorem Slope.Exact.hankel (e : g.Exact N h k) (a b : F) :
    residue N h k (fun x => g.pol x*((x-a)*(x-b))) = g.det*raw N h k 1 := by
  let C := g.beta^2-g.gamma
  have hq : (fun x : F => g.pol x*((x-a)*(x-b))) =
      fun x => C*a*b+(-C*(a+b)-g.beta*a*b)*x+
        (C+g.beta*(a+b)+a*b)*x^2+(-g.beta-a-b)*x^3+1*x^4 := by
    funext x
    unfold Slope.pol C
    ring
  rw [hq,collect,e.base,e.second,e.third,e.fourth]
  unfold Slope.det C
  ring

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
