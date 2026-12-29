module

public import BHMainPhysicalDomains
public import BHT1LiteralIndex

public section

noncomputable section

namespace BHMain.Physical
open BHP3Rect.Numbered (rows)
open Butson.LinearDephase (anchored)
open Butson.TensorScale.Literal (full primed)
open Butson.SheetMeasure.Moments (tensor)
open Butson.SheetMeasure.Physical (Balanced)

variable {I K : Type} [Field K] [Fintype I] [DecidableEq I] [Nonempty I]

omit [Nonempty I] in
theorem actual_hadamard {A : Matrix I I ℂ} (h : Balanced A) :
    BHT11Amplify.hadamard A :=
  ⟨h.flat, fun i => (h.rows i i).trans (ite_eq_left rfl),
    fun i t ne => (h.rows i t).trans (ite_eq_right ne)⟩

omit [DecidableEq I] [Nonempty I] in
theorem same_rows (σ : K →+* ℂ) (A : Matrix I I ℂ) :
    rows σ A = Exceptional.space σ A := by
  apply Submodule.ext
  intro X
  exact Iff.rfl

omit [DecidableEq I] [Nonempty I] in
theorem same_mark (σ : K →+* ℂ) (A : Matrix I I ℂ) (a : I) :
    rows σ A ⊓ anchored K a =
    BHT11Prime.MarkCut.marked (Exceptional.space σ A) a a := by
  rw [same_rows]
  apply Submodule.ext
  intro X
  change (X ∈ Exceptional.space σ A ∧ (∀ i, X i a = 0) ∧ ∀ j, X a j = 0) ↔
    X ∈ Exceptional.space σ A ∧ (∀ j, X a j = 0) ∧ ∀ i, X i a = 0
  exact ⟨fun h => ⟨h.1,h.2.2,h.2.1⟩,fun h => ⟨h.1,h.2.2,h.2.1⟩⟩

omit [Nonempty I] in
theorem full_cast (σ : K →+* ℂ) (A : Matrix I I ℂ) (r : ℕ) :
    full σ A r = (BHT11Amplify.full σ (tensor r A) : ℝ) := by
  change (Module.finrank K ↥(rows σ (tensor r A)) : ℝ) = _
  rw [same_rows, Exceptional.full_space]

omit [Nonempty I] in
theorem prime_cast (σ : K →+* ℂ) (A : Matrix I I ℂ)
    (a : ∀ r : ℕ, Fin r → I) (r : ℕ) :
    primed σ A a r = (Exceptional.held σ (tensor r A) (a r) (a r) : ℝ) := by
  change (Module.finrank K ↥(rows σ (tensor r A) ⊓ anchored K (a r)) : ℝ) = _
  unfold Exceptional.held
  rw [same_mark]

theorem match_E (A : Matrix I I ℂ) (r : ℕ) :
    full Complex.ofRealHom A r = E (pack (tensor r A)) :=
  full_cast Complex.ofRealHom A r

theorem match_Q (A : Matrix I I ℂ) (r : ℕ) :
    full (Rat.castHom ℂ) A r = Q (pack (tensor r A)) :=
  full_cast (Rat.castHom ℂ) A r

theorem match_E' (A : Matrix I I ℂ) (a : ∀ r : ℕ, Fin r → I) (r : ℕ) :
    primed Complex.ofRealHom A a r = E' (frame (tensor r A) (a r) (a r)) :=
  prime_cast Complex.ofRealHom A a r

theorem match_Q' (A : Matrix I I ℂ) (a : ∀ r : ℕ, Fin r → I) (r : ℕ) :
    primed (Rat.castHom ℂ) A a r = Q' (frame (tensor r A) (a r) (a r)) :=
  prime_cast (Rat.castHom ℂ) A a r

end BHMain.Physical
