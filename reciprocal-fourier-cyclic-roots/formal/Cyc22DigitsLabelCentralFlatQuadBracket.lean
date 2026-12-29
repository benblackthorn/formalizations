module

public import Cyc22DigitsLabelCentralFlatQuadGap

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

/-- Coordinatewise weighted difference of two four-entry words. -/
abbrev splice (α β : ℂ) (l m : Four ℤ) : Four ℂ :=
  (α*l.1-β*m.1,fun i => α*l.2 i-β*m.2 i)

theorem splice_price (q : C22ProjectiveRoot) (t : Quartet) (l m : Four ℤ) (δ : F)
    (α β : ℂ) :
    wave4 q t (splice α β l m) δ = α*evaluate4 q t l δ - β*evaluate4 q t m δ := by
  simp only [evaluate4,wave4,act,embed3]
  ring

theorem splice_steady (hs : Steady q α) (hi : Steady q β) (l m : Four ℤ) :
    Steady4 q (splice α β l m) := by
  have he (x y : ℤ) : Steady q (α*x-β*y) :=
    Steady.sub (Steady.mul hs (constant_steady q x)) (Steady.mul hi (constant_steady q y))
  exact ⟨he _ _,fun i => he _ _⟩

/-- An annihilator with square-unit-steady coefficients splits on
the two integer columns. The exceptional gap is used literally. -/
theorem split_price (ht : Separated t) (hd : δ ≠ 0)
    (hg : contrast q t l m (-δ) δ ≠ 0) (hs : Steady q α) (hi : Steady q β) :
    α * evaluate4 q t m δ - β * evaluate4 q t l δ = 0 ↔ α = 0 ∧ β = 0 := by
  constructor
  · intro he
    have hz := phase_four ht hd (splice_steady hs hi m l)
      ((splice_price q t m l δ α β).trans he)
    have hh : α * evaluate4 q t m (-δ) - β * evaluate4 q t l (-δ) = 0 := by
      rw [← splice_price,hz]
      simp [wave4,act]
    have kill (x u v : ℂ) (h :
        x * contrast q t l m (-δ) δ =
          u * (α * evaluate4 q t m δ - β * evaluate4 q t l δ) -
          v * (α * evaluate4 q t m (-δ) - β * evaluate4 q t l (-δ))) : x = 0 := by
      rw [he,hh,mul_zero,mul_zero,sub_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hg
    exact ⟨kill α (evaluate4 q t l (-δ)) (evaluate4 q t l δ) (by unfold contrast; ring),
      kill β (evaluate4 q t m (-δ)) (evaluate4 q t m δ) (by unfold contrast; ring)⟩
  rintro ⟨rfl,rfl⟩
  ring

/-- Combination cancelling the evaluations of two words at the chosen point. -/
abbrev crossWord (q : C22ProjectiveRoot) (t : Quartet) (l m : Four ℤ) (δ : F) :=
  splice (evaluate4 q t m δ) (evaluate4 q t l δ) l m

theorem cross_value (q : C22ProjectiveRoot) (t : Quartet) (l m : Four ℤ) (δ ν : F) :
    wave4 q t (crossWord q t l m δ) ν = contrast q t l m ν δ := by
  rw [crossWord,splice_price,contrast]
  ring

theorem cross_ne (hg : contrast q t l m (-δ) δ ≠ 0) : crossWord q t l m δ ≠ 0 := by
  intro he
  apply hg
  rw [← cross_value,he]
  simp [wave4,act]

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
