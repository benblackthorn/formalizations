module

public import BHP3DiagonalFour
public import Mathlib.Data.Fin.VecNotation

public section

/- At wheel k, g uses t=ζ^(2^k); s uses roots from the reciprocal
parameter, and its spare line always has value t³. -/
namespace BHP3Rect.Spectrum.Listed
open BHP3Rect.Integral

/-- Choices of parameter and inversion in the order of the four powers of two. -/
@[expose] def direct (k : Fin 4) : Route :=
  ![(false,false),(true,false),(false,true),(true,true)] k

/-- Reverse the reciprocal choice while retaining the selected triple. -/
@[expose] def flip (u : Route) : Route := (u.1,!u.2)

/-- Zero-based index among the four nontrivial fifth roots after cubing the phase. -/
@[expose] def remaining (k : Fin 4) : Fin 4 := ![2,0,1,3] k

/-- Nonzero residues modulo five in the order of successive powers of two. -/
private def wheel (k : Fin 4) : ℕ := ![1,2,4,3] k

variable {z : ℂ}

private theorem reduce (hz : z^5 = 1) (n : ℕ) : z^n = z^(n%5) := by
  calc
    _ = z^(n%5) * (z^5)^(n/5) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ = _ := by rw [hz,one_pow,mul_one]

theorem reflected_parameter (hz : z^5 = 1) (u : Route) :
    (param z (flip u))^4 = param z u := by
  have h {t : ℂ} (ht : t^5 = 1) : (t^4)^4 = t := by
    linear_combination t * (t^10 + t^5 + 1) * ht
  rcases u with ⟨a,b⟩
  cases a <;> cases b
  · exact h hz
  · rfl
  · exact h (fifth_power hz 2)
  · rfl

theorem stamps (hz : z^5 = 1) (k : Fin 4) :
    phaseAt (powers z hz) k = param z (direct k) ∧
    phaseAt (powers z hz) k = (param z (flip (direct k)))^4 ∧
    (phaseAt (powers z hz) k)^3 = z^((remaining k).val+1) := by
  have e : phaseAt (powers z hz) k = z^(wheel k) := by
    change z^((2 : F)^k.val).val = _
    rw [show ((2 : F)^k.val).val = wheel k by fin_cases k <;> decide]
  have hg : z^(wheel k) = param z (direct k) := by
    fin_cases k
    · exact pow_one _
    · rfl
    · rfl
    · change z^3 = (z^2)^4
      linear_combination -(z^3) * hz
  have h₃ : (wheel k*3)%5 = (remaining k).val+1 := by fin_cases k <;> decide
  refine ⟨e.trans hg, (e.trans hg).trans (reflected_parameter hz (direct k)).symm, ?_⟩
  rw [e, ← pow_mul, reduce hz (wheel k*3), h₃]

end BHP3Rect.Spectrum.Listed
