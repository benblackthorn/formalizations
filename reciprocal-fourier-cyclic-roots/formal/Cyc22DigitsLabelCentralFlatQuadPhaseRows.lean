module

public import Cyc22DigitsLabelCentralFlatQuadDPath

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

variable {u k : F} {τ : ℂ} {b c : Bool} {U V : Shore} {N : Keys}

variable {l m : Four ℤ} {δ ν : F} {α β : ℂ}

/-- Four-site wave evaluated on an integer word embedded in the complex numbers. -/
abbrev evaluate4 (q : C22ProjectiveRoot) (t : Quartet) (l : Four ℤ) (ν : F) : ℂ :=
  wave4 q t (lift4 l) ν

/-- Alternating product of two word evaluations at two frequencies. -/
abbrev contrast (q : C22ProjectiveRoot) (t : Quartet) (l m : Four ℤ) (ν δ : F) : ℂ :=
  evaluate4 q t l ν * evaluate4 q t m δ - evaluate4 q t m ν * evaluate4 q t l δ

/-- Combination of six arrow pairs weighted by two-coordinate minors. -/
abbrev sixArrows (t : Quartet) (l m : Four ℤ) (ν δ : F) : CoeffRow :=
  multiple (l.1*m.2 0 - m.1*l.2 0) (arrowPair ν δ t.1 (t.2 0)) +
  multiple (l.1*m.2 1 - m.1*l.2 1) (arrowPair ν δ t.1 (t.2 1)) +
  multiple (l.1*m.2 2 - m.1*l.2 2) (arrowPair ν δ t.1 (t.2 2)) +
  multiple (l.2 0*m.2 1 - m.2 0*l.2 1) (arrowPair ν δ (t.2 0) (t.2 1)) +
  multiple (l.2 0*m.2 2 - m.2 0*l.2 2) (arrowPair ν δ (t.2 0) (t.2 2)) +
  multiple (l.2 1*m.2 2 - m.2 1*l.2 2) (arrowPair ν δ (t.2 1) (t.2 2))

theorem arrow_mass (t : Quartet) (l m : Four ℤ) (ν δ : F) :
    massAt (sixArrows t l m ν δ) = 0 := by
  simp only [sixArrows,map_add,mass_multiple]
  simp only [massAt,arrowPair,map_sub,pair_spot,sub_self,mul_zero,add_zero]

theorem arrow_price (q : C22ProjectiveRoot) (t : Quartet) (l m : Four ℤ) (ν δ a : F) :
    priceAt q a (sixArrows t l m ν δ) = contrast q t l m (a*ν) (a*δ) := by
  have he (n : ℤ) (f : CoeffRow) : priceAt q a (multiple n f) = (n : ℂ)*priceAt q a f :=
    multiple_at _ _ _
  simp only [sixArrows,map_add,he]
  simp only [priceAt,arrowPair,map_sub,pair_spot,phaseKey,mul_add,← mul_assoc,
    capWave_add,Int.cast_sub,Int.cast_mul,contrast,evaluate4,wave4,wave,act,embed3]
  ring

theorem contrast_move (ha : a ≠ 0) (he : contrast q t l m ν δ = 0) :
    contrast q t l m (a*ν) (a*δ) = 0 := by
  rw [← arrow_price]
  apply transfer q _ ha
  rw [arrow_price,one_mul,one_mul,he]

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
