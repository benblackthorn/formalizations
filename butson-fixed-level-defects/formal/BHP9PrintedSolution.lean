module

public import BHP9PrintedStatement
public import BHP9PrintedExactEditionStatement

import BHP9PrintedPhysical
import BHP9PrintedExactLevel
import Mathlib.RingTheory.RootsOfUnity.Complex

public section

namespace BHP9.Printed.Solution

open Filter
open scoped Real Topology
open BHT1TensorStatement (full primed)
open BHP3Rect.Numbered (rows defects)
open Butson.LinearDephase (anchored)
open Butson.SheetMeasure.Moments (tensor)

variable {I F : Type} [Fintype I] [DecidableEq I] [Field F]

private theorem read_full (σ : F →+* ℂ) (A : Matrix I I ℂ) (r : ℕ) :
    full σ A r = (Module.finrank F ↥(rows σ (tensor r A)) : ℝ) := by
  change (Module.finrank F ↥(Submodule.span F
    (↑(rows σ (tensor r A)) : Set (Matrix (Fin r → I) (Fin r → I) F))) : ℝ) = _
  rw [Submodule.span_eq]

private theorem read_mark (σ : F →+* ℂ) (A : Matrix I I ℂ)
    (a : ∀ r : ℕ, Fin r → I) (r : ℕ) :
    primed σ A a r = (Module.finrank F ↥(rows σ (tensor r A) ⊓ anchored F (a r)) : ℝ) := by
  change (Module.finrank F ↥(Submodule.span F
    (↑(rows σ (tensor r A) ⊓ anchored F (a r)) :
      Set (Matrix (Fin r → I) (Fin r → I) F))) : ℝ) = _
  rw [Submodule.span_eq]

private theorem read_ratios {A : Matrix I I ℂ} {a : ∀ r : ℕ, Fin r → I}
    (h : Clock.Bound A a) : decay A a := by
  simpa only [decay, read_full, read_mark, Clock.Bound, Clock.realDim, Clock.jointDim,
    defects, Nat.cast_pos] using h

private theorem size_sq (r : ℕ) : (N r : ℝ)^2 = (36 : ℝ)^r := by
  unfold N
  rw [Nat.cast_pow, pow_two, ← mul_pow]
  norm_num

/-- Derive Proposition 9 from the physical tensor theorem. -/
theorem _root_.BHP9.Printed.ExactEdition.answer : BHP9.Printed.ExactEdition.claim := by
  obtain ⟨_,limit,upper,each⟩ := BHP9.Printed.physical
  have base := each (fun _ _ => 0)
  refine ⟨?_, ?_, read_ratios base.1, ?_⟩
  · simpa only [size_sq, read_full, Clock.realDim] using limit
  · simpa only [size_sq, read_full, Clock.Upper, Clock.scale, Clock.jointDim] using upper
  · intro q nq hq
    have hz : IsPrimitiveRoot (positive q) q := Complex.isPrimitiveRoot_exp q (NeZero.ne q)
    have bound := (base.2 q (positive q) hq hz).2 (fun _ _ => (0,0))
    exact ⟨read_ratios bound, fun r hr => BHP9.Printed.ExactLevel.level_q q hq r hr⟩

/-- Direct instantiation of the combined answer on the first clock and height. -/
theorem _root_.BHP9.Printed.ExactEdition.at_twelve_one :
    IsLeast (BHP3Printed.levels (BHT1TensorStatement.power (K 12) 1)) 12 :=
  (BHP9.Printed.ExactEdition.answer.2.2.2 12 (dvd_refl 12)).2 1 (by decide)

end BHP9.Printed.Solution
