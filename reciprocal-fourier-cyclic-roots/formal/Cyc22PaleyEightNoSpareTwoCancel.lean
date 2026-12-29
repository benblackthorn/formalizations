module

public import Cyc22PlaneCloud
public import Cyc22PaleyEightNoSpareTwoPrices

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace TwoCut

open FiveCut FourCut

/-- Three-site Vandermonde product for the two-cut formulas. -/
abbrev delta := @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.vand
/-- Pairwise distinctness of the three field arguments. -/
abbrev distinct3 :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane.Separated

theorem delta_ne {a b c : F} (e : distinct3 a b c) : delta a b c ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr e.1.symm) (sub_ne_zero.mpr e.2.1.symm))
    (sub_ne_zero.mpr e.2.2.symm)

/-- Difference of product coefficients under exchange of the two quartets. -/
abbrev gap (x y : Quartet) (h t : F) (n : ℕ) (a b c : F) :=
  (script x h a b * script y h c t).coeff n -
    (script y h a b * script x h c t).coeff n

/-- Weighted cyclic sum of the supplied three-argument function. -/
abbrev SumThree (g : F → F → F → F) (a b c t : F) :=
  weightAt a b c t * g a b c + weightAt b c a t * g b c a +
    weightAt c a b t * g c a b

variable {x y : Quartet} {h a b c t : F}

theorem Balance.coeff (f : Balance x y h a b c t) {n : ℕ} (r : n ≤ 6) :
    SumThree (gap x y h t n) a b c t = 0 := by
  have e := f n r
  simp only [cyclic,single,Polynomial.coeff_add,Polynomial.coeff_C_mul] at e
  unfold SumThree gap
  linear_combination e

/-- Move a fixed scalar across all three cyclic terms at once. -/
theorem Balance.weighted (f : Balance x y h a b c t) {n : ℕ} (r : n ≤ 6)
    (d k : F) (g : F → F → F → F)
    (e : ∀ u v w, d*gap x y h t n u v w = k*g u v w) :
    k * SumThree g a b c t = 0 := by
  have s := f.coeff r
  unfold SumThree at s ⊢
  linear_combination d*s - weightAt a b c t*e a b c -
    weightAt b c a t*e b c a - weightAt c a b t*e c a b

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
