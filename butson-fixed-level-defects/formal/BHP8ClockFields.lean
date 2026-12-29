module

public import BHP8SiteFixed
public import BHP3OrderedDefects

import BHClockIndexTransport
import BHT1GaugeCut

public section

/- Scalar ranks and the first anchor of the very same H^⊗r ⊗ F_q.
   The singleton coordinate below belongs only to a reuse of the
   field comparison on this matrix, and is removed on both sides. -/
noncomputable section

namespace Butson.EightMoment
open Butson.ClockPlacement (pull full_rank)
open Butson.SheetMeasure.Moments (tensor)
open Butson.TensorScale.Literal.Bridge (both)
open Butson.TensorScale.Literal.GaugeCut (gauge_in)
open Butson.LinearDephase (tangent_finrank)
open BHP3Rect.Numbered (rows defects)

private theorem one_rank {I K : Type} [Fintype I] [DecidableEq I] [Field K]
    (σ : K →+* ℂ) (M : Matrix I I ℂ) :
    Module.finrank K (rows σ M) = Module.finrank K (rows σ (tensor 1 M)) := by
  have eq : tensor 1 M = pull ℂ (lastOnly I) M := by
    apply Matrix.ext
    exact singleton_entry M
  rw [eq]
  exact (full_rank (lastOnly I) σ M).symm

variable {q : ℕ} [NeZero q]

theorem clock_fields (h : 8 ∣ q) (r : ℕ) :
    Module.finrank ℝ (rows Complex.ofRealHom (clock q r)) =
      Module.finrank ℂ (fixedSpace h r {1}) ∧
    Module.finrank ℚ (rows (Rat.castHom ℂ) (clock q r)) =
      Module.finrank ℂ (fixedSpace h r Set.univ) := by
  have d := (both (primitive q) (clock_level h r) (clock_gram q r) 1).1
  exact ⟨(one_rank Complex.ofRealHom (clock q r)).trans
           (d.1.trans (fixedEquiv h r {1}).finrank_eq.symm),
         (one_rank (Rat.castHom ℂ) (clock q r)).trans
           (d.2.trans (fixedEquiv h r Set.univ).finrank_eq.symm)⟩

/-- Anchor at the constant zero word and the zero Fourier label. -/
@[expose] def origin (q r : ℕ) : Extended q r := ((fun _ => 0),0)

theorem clock_first (h : 8 ∣ q) (r : ℕ) :
    let d := defects (clock q r) (origin q r)
    Module.finrank ℂ (fixedSpace h r {1}) = (2 * (6^r*q) - 1) + d.1 ∧
    Module.finrank ℂ (fixedSpace h r Set.univ) = (2 * (6^r*q) - 1) + d.2 := by
  have e := tangent_finrank (origin q r) _ (gauge_in (clock_gram q r) Complex.ofRealHom)
  have j := tangent_finrank (origin q r) _ (gauge_in (clock_gram q r) (Rat.castHom ℂ))
  rw [clock_order (q := q) r] at e j
  exact ⟨(clock_fields h r).1.symm.trans e.1,(clock_fields h r).2.symm.trans j.1⟩

end Butson.EightMoment
