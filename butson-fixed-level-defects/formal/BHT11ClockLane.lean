module

public import BHC5FourierLetter
public import Mathlib.Analysis.Complex.Basic
import BHC5LiteralClock
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/-! Only realized clock cosets are labels. The empty word and d=0
use the same definitions, with no division by d. -/
noncomputable section
open Butson.FourierLetter Butson.SheetMeasure
open scoped ComplexConjugate
namespace Butson.PrimeClock

/-- Length-`r` residue word giving a site or a frequency of the Fourier factor. -/
abbrev Word (p r : ℕ) := Fin r → ZMod p
variable {p r : ℕ} {ξ : ℂ}

/-- Difference of two residue words scaled by the twisting unit. -/
@[expose] def freq (v : (ZMod p)ˣ) (a c : Word p r) : Word p r :=
  fun t => (v : ZMod p) * (c t - a t)

variable [NeZero p]

/-- Character pairing given by the product of the one-coordinate phases. -/
@[expose] def wave (ξ : ℂ) (d b : Word p r) : ℂ :=
  ∏ t, tone ξ (d t * b t)

theorem phase (hz : IsPrimitiveRoot ξ p) (v : (ZMod p)ˣ)
    {n : ℕ} (hv : (n : ZMod p) = (v : ZMod p)) (a c d b : Word p r) :
    wave ξ a b ^ n * conj (wave ξ c b ^ n) * wave ξ d b =
      wave ξ (d - freq v a c) b := by
  unfold wave
  rw [← Finset.prod_pow, ← Finset.prod_pow, map_prod,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun t _ => ?_)
  rw [Partial.tone_pow hz, Partial.tone_pow hz, hv, Partial.tone_neg hz,
    ← tone_add hz, ← tone_add hz]
  apply congrArg (tone ξ)
  change _ = (d t - (v : ZMod p) * (c t - a t)) * b t
  ring

theorem select_sum (hz : IsPrimitiveRoot ξ p) (d e : Word p r) :
    (∑ b : Word p r, wave ξ (d - e) b) = if d = e then (p : ℂ)^r else 0 := by
  calc
    _ = ∏ t : Fin r, ∑ j : ZMod p, tone ξ ((d t - e t) * j) := by
      rw [Fintype.prod_sum (κ := fun _ : Fin r => ZMod p)
        (fun t j => tone ξ ((d t - e t) * j))]; rfl
    _ = _ := by
      simp only [tone_sum hz, sub_eq_zero, Fintype.prod_ite_zero, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, funext_iff]

end Butson.PrimeClock
end
