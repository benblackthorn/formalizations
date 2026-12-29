module

public import Cyc22IntegralReconstruct
public import Cyc22IntegralNormal
public import Cyc22PaleySixFieldPascal
import Mathlib.Data.Fin.VecNotation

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

/-- The disjoint sum labels the two original columns at a shared key separately. -/
abbrev Spots (P N : Keys) := (↥P ⊕ ↥N)

variable {M L : Keys}

/-- Evaluation board combining four major rows with two minor rows. -/
@[expose] def four (u : IntegralDual M) (v : IntegralDual L) (P N : Keys) :
    Table (Fin 5) (Spots P N) where
  body s := match s with
    | .inl x => ![row u 0 x, row u 1 x, row u 2 x, row v 0 x, row v 1 x]
    | .inr x => ![row u 0 x, row u 1 x, row u 2 x, -(row v 0 x), -(row v 1 x)]
  high s := match s with
    | .inl x => row u 3 x
    | .inr x => row u 3 x

/-- Evaluation board combining five major rows with a singleton. -/
@[expose] def five (u : IntegralDual M) (v : IntegralDual L) (P N : Keys) :
    Table (Fin 5) (Spots P N) where
  body s := match s with
    | .inl x => ![row u 0 x, row u 1 x, row u 2 x, row u 3 x, row u 4 x]
    | .inr x => ![row u 0 x, row u 1 x, row u 2 x, row u 3 x, row u 4 x]
  high s := match s with
    | .inl x => row v 0 x
    | .inr x => -(row v 0 x)

/-- Fourier multiplier scaled by the other dual denominator. -/
abbrev cost (q : C22ProjectiveRoot) (M : Keys) (A : Signal)
    (v : IntegralDual L) (i : ℕ) : ℂ :=
  multiplier q M A i * (v.D : ℂ)

/-- Integral row polynomial evaluated at the unit wave minus one. -/
abbrev value (q : C22ProjectiveRoot) (u : IntegralDual M) (x : F) (i : ℕ) : ℂ :=
  atInt (capWave q 1 - 1) (row u i x)

theorem cost_live (q : C22ProjectiveRoot) (u : IntegralDual M) (v : IntegralDual L)
    {A : Signal} (ha : Within M A) (hne : A ≠ 0) :
    ∃ i < M.card, cost q M A v i ≠ 0 := by
  obtain ⟨i,hi,he⟩ := multiplier_live q u ha hne
  exact ⟨i,hi,mul_ne_zero he (D_ne v)⟩

theorem cost_sum (q : C22ProjectiveRoot) (u : IntegralDual M) (v : IntegralDual L)
    {A : Signal} (ha : Within M A) (x : F) :
    (∑ i ∈ Finset.range M.card, value q u x i * cost q M A v i) =
      (u.D : ℂ) * ft q A x * (v.D : ℂ) := by
  rw [← reconstruct q u ha,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cost,value,← mul_assoc,mul_comm _ (multiplier q M A i)]

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
