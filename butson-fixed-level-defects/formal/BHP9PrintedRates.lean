module

public import BHP9PrintedLink
public import BHP9ClockGauge
public import BHC5BalanceTensor

import BHP9PrintedAxes
import BHP9PrintedWords

public section

namespace BHP9.Printed.Link
open Butson.SheetMeasure.Moments (tensor)
open Butson.SheetMeasure.Physical (Balanced balanced_tensor)
open BHP3Rect.Numbered (defects)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable {A B : Matrix I I ℂ} (e : Link A B)

include e

omit [Nonempty I] in
theorem real_eq : Clock.realDim A = Clock.realDim B :=
  funext fun r => (e.words r).whole Complex.ofRealHom

omit [Nonempty I] in
theorem joint_eq : Clock.jointDim A = Clock.jointDim B :=
  funext fun r => (e.words r).whole (Rat.castHom ℂ)

omit [Nonempty I] in
theorem marks (b : Balanced B) (a d : ∀ n : ℕ, Fin n → I) (r : ℕ) :
    defects (tensor r A) (a r) = defects (tensor r B) (d r) := by
  have h := balanced_tensor b r
  exact (e.words r).same_defects (fun i k ne => (h.rows i k).trans (ite_eq_right ne)) (a r) (d r)

omit [Nonempty I] in
theorem bound (b : Balanced B) (a d : ∀ n : ℕ, Fin n → I) (h : Clock.Bound B d) :
    Clock.Bound A a := by
  unfold Clock.Bound at h ⊢
  simp only [e.real_eq, e.joint_eq, e.marks b a d]
  exact h

end BHP9.Printed.Link
