module

public import Cyc22PaleyBandSixSkewCount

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

namespace Residues

/-- Nonzero squares modulo eleven in multiplicative order. -/
@[expose] def squares : Keys := {1,3,9,5,4}

/-- Sum of the function over multiples of the five nonzero squares. -/
@[expose] def period (f : F → ℂ) (u : F) : ℂ :=
  f (u*1) + f (u*3) + f (u*9) + f (u*5) + f (u*4)

/-- Difference of the periods at one and minus one. -/
@[expose] def delta (f : F → ℂ) := period f 1 - period f (-1)

/-- Weighted differences of periods at opposite translates. -/
@[expose] def response (f : F → ℂ) (e : ℂ) (u : F) : ℂ :=
  e * (period f (u-1) - period f (u+1)) + (period f (u-3) - period f (u+3))

theorem cycle (f : F → ℂ) (u : F) : period f (u*3) = period f u := by
  simp only [period,mul_assoc,mul_one,show (3:F)*3 = 9 by decide,
    show (3:F)*9 = 5 by decide,show (3:F)*5 = 4 by decide,show (3:F)*4 = 1 by decide]
  ring

theorem classes (f : F → ℂ) (u : F) :
    period f (u*3) = period f u ∧ period f (u*9) = period f u ∧
    period f (u*5) = period f u ∧ period f (u*4) = period f u := by
  have h₁ := cycle f u
  have h₂ := (cycle f (u*3)).trans h₁
  rw [mul_assoc,show (3:F)*3 = 9 by decide] at h₂
  have h₃ := (cycle f (u*9)).trans h₂
  rw [mul_assoc,show (9:F)*3 = 5 by decide] at h₃
  have h₄ := (cycle f (u*5)).trans h₃
  rw [mul_assoc,show (5:F)*3 = 4 by decide] at h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem period_card (f : F → ℂ) :
    period f 3 = period f 1 ∧ period f 9 = period f 1 ∧
    period f 5 = period f 1 ∧ period f 4 = period f 1 ∧
    period f (-3) = period f (-1) ∧ period f (-9) = period f (-1) ∧
    period f (-5) = period f (-1) ∧ period f (-4) = period f (-1) := by
  have h := classes f 1
  have g := classes f (-1)
  simp only [one_mul] at h
  simp only [neg_one_mul] at g
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,g⟩

end Residues

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
