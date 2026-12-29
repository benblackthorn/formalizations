module

public import Order25GapPairOff

public section

/- Fourier characteristic polynomial on all ordered cells.
   No prior normality or eigenbasis is assumed. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open Polynomial
open Spectral (Mat Grid)

/-- The fifth cyclotomic polynomial over the complex numbers. -/
def sumFive : Polynomial ℂ := X^4 + X^3 + X^2 + X + 1

theorem factor :
    (X^5-1 : Polynomial ℂ)^145 = sumFive^25 * fourier := by
  have d : (X^5-1 : Polynomial ℂ)^25 = sumFive^25 * (X-1)^25 := by
    rw [← mul_pow]
    exact congrArg (fun P : Polynomial ℂ => P^25)
      (show (X^5-1 : Polynomial ℂ) = sumFive * (X-1) by unfold sumFive; ring)
  rw [show (145 : ℕ) = 25+120 by decide,pow_add,d,mul_assoc,fourier]

theorem annihilator {M : Mat} (spectrum : M.charpoly = fourier) :
    (M^5-1)^145 = 0 := by
  have d := congrArg (fun P : Polynomial ℂ => aeval M P) factor
  change aeval M ((X^5-1 : Polynomial ℂ)^145) = aeval M (sumFive^25 * fourier) at d
  rw [← spectrum,map_mul,Matrix.aeval_self_charpoly,mul_zero] at d
  simpa only [map_pow,map_sub,aeval_X,map_one] using d

open LegendrePairs.Order25.Lines (tone tone_zero tone_add)

/-- Left multiplication takes each output row from one input row times a fifth root of unity. -/
@[expose]
def Tagged (M : Mat) : Prop :=
  ∀ i : Grid, ∃ (d : F) (k : Grid), ∀ (N : Mat) (j : Grid), (M*N) i j = tone d * N k j

theorem powers {M : Mat} (t : Tagged M) (n : ℕ) : Tagged (M^n) := by
  induction n with
  | zero =>
    intro i
    exact ⟨0,i,fun N j => by rw [pow_zero,one_mul,tone_zero,one_mul]⟩
  | succ n ih =>
    intro i
    obtain ⟨d,k,h⟩ := t i
    obtain ⟨a,b,v⟩ := ih k
    exact ⟨d+a,b,fun N j => by rw [pow_succ',mul_assoc,h,v,tone_add,mul_assoc]⟩

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
