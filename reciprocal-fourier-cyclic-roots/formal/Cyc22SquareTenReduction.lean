module

public import Cyc22PaleyBandSixUpperJet
public import Cyc22SquareTenGauss
public import Cyc22EraseFourExpo
public import Cyc22EraseFourCyclotomic
public import Cyc22EraseFourSparse
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSix.Upper
  renaming Jet → Reduced

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound (wave)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
  (wave_order wave_pow)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
  (series E1 E2 E3 E4 series_pow integral_divisor phi B)
open Polynomial
namespace Residue

/-- Integer polynomial ring for the width-ten residue test. -/
abbrev Integral :=
  @Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet.P

/-- Substitution of the scaled series into a reduced polynomial. -/
@[expose] noncomputable def route : Integral →ₐ[ℤ] Reduced := aeval (series (X : Reduced) 1)

theorem routeX : route X = series X 1 := aeval_X _

theorem routeB : route B = X * E1 (X : Reduced) 1 := by
  rw [B,map_sub,routeX,map_one,series]
  ring

theorem routePhi : route (cyclotomic 11 ℤ) = X^10 * E1 (X : Reduced) 1 ^ 10 := by
  have kill : (11 : Reduced) = 0 := by
    rw [← map_ofNat (C : Z →+* Reduced),show (11 : Z) = 0 by decide,map_zero]
  rw [phi,map_add,map_mul,map_pow,map_ofNat,kill,zero_mul,zero_add,routeB,mul_pow]

/-- A common integral polynomial realizes both the complex value and the jet. -/
@[expose] def Linked (q : ℂ) (w : Frame.MapKey) (z : ℂ) (f : Reduced) : Prop :=
  ∃ p : Integral, aeval (wave q w 1) p = z ∧ route p = f

/-- Existence of a linked polynomial divisible by the prescribed power with given coefficient. -/
@[expose] def Lead (q : ℂ) (w : Frame.MapKey) (z : ℂ) (n : ℕ) (a : Z) : Prop :=
  ∃ d : Reduced, Linked q w z (X^n * (C a + X*d))

variable {q : ℂ} {w : Frame.MapKey} {a b : Z} {x y : ℂ} {n m : ℕ}

theorem Lead.vanish (h : Lead q w x n a) (hq : IsPrimitiveRoot q 22)
    (small : n < 10) (zero : x = 0) : a = 0 := by
  obtain ⟨d,p,r,e⟩ := h
  obtain ⟨z,hz⟩ := integral_divisor (wave_order hq w) (r.trans zero)
  rw [hz,map_mul,routePhi] at e
  have split : (X : Reduced)^10 = X^n * X * X^(9-n) := by
    rw [←pow_succ,←pow_add,show n+1+(9-n)=10 by omega]
  have y : C a + X*d =
      X*(X^(9-n) * E1 (X : Reduced) 1 ^ 10 * route z) := by
    apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero : (X : Reduced) ≠ 0))
    rw [←e,split]
    ring
  have at0 := congrArg (Polynomial.eval (0 : Z)) y
  simpa only [eval_add,eval_C,eval_mul,eval_X,zero_mul,add_zero] using at0

theorem Lead.add (h : Lead q w x n a) (g : Lead q w y n b) :
    Lead q w (x+y) n (a+b) := by
  obtain ⟨c,p,r,e⟩ := h
  obtain ⟨d,t,s,f⟩ := g
  refine ⟨c+d,p+t,by rw [map_add,r,s],?_⟩
  rw [map_add,e,f,map_add]
  ring

theorem Lead.sub (h : Lead q w x n a) (g : Lead q w y n b) :
    Lead q w (x-y) n (a-b) := by
  obtain ⟨c,p,r,e⟩ := h
  obtain ⟨d,t,s,f⟩ := g
  refine ⟨c-d,p-t,by rw [map_sub,r,s],?_⟩
  rw [map_sub,e,f,map_sub]
  ring

theorem Lead.mul (h : Lead q w x n a) (g : Lead q w y m b) :
    Lead q w (x*y) (n+m) (a*b) := by
  obtain ⟨c,p,r,e⟩ := h
  obtain ⟨d,t,s,f⟩ := g
  refine ⟨C a*d+C b*c+X*c*d,p*t,by rw [map_mul,r,s],?_⟩
  rw [map_mul,e,f,map_mul,pow_add]
  ring

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
