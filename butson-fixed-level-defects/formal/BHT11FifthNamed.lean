module

public import BHT11FifthGapStatement
public import BHT11SwapJoined
public import BHLinearDephase
import BHT11SwapProduct

public section

noncomputable section
namespace BHT11FifthGap.Explicit

open BHT11Amplify
open BHP3Rect
open Butson.ShiftChart.Swap
open Butson.LinearDephase (anchored)
open Butson.PrimeClock (paired)

/-- The body of the original existential, on the solution side only. -/
@[expose] def witness (H : Matrix Base Base ℂ) : Prop :=
    Fintype.card Base = 25 ∧ (∀ i j, H i j ^ 5 = 1) ∧ hadamard H ∧
    (marked Complex.ofRealHom H, marked (Rat.castHom ℂ) H) = (64,40) ∧
    ∀ r : ℕ, 625 * full Complex.ofRealHom (board H r) =
      625 * full (Rat.castHom ℂ) (board H r) + 24 * Fintype.card (Axis r)^2

theorem original_predicate : printed ↔ ∃ H, witness H := Iff.rfl

/-- Explicit quintic seed with a single transposition among its five block permutations. -/
@[expose] def model : Matrix Base Base ℂ := matrix fifth

theorem board_paired (r : ℕ) :
    board model r = paired (p := 5) (r := r) (matrix fifth) fifth :=
  Product.same r

theorem marked_rows {K : Type} [Field K] (σ : K →+* ℂ) (H : Matrix Base Base ℂ) :
    marked σ H = Module.finrank K ↥(Numbered.rows σ H ⊓ anchored K (0,0)) := by
  let T := Numbered.rows σ H ⊓ anchored K (0,0)
  have e : Submodule.span K (T : Set _) = T := by rw [Submodule.span_eq]
  exact congrArg (fun U : Submodule K (Matrix Base Base K) => Module.finrank K ↥U) e

theorem full_rows {I : Type} [Fintype I] {K : Type} [Field K]
    (σ : K →+* ℂ) (M : Matrix I I ℂ) :
    full σ M = Module.finrank K (Numbered.rows σ M) := by
  let T := Numbered.rows σ M
  have e : Submodule.span K (T : Set _) = T := by rw [Submodule.span_eq]
  exact congrArg (fun U : Submodule K (Matrix I I K) => Module.finrank K ↥U) e

/-- The unprimed ranks and size refer to this literal board, before taking a difference. -/
theorem full_named (r : ℕ) :
    Fintype.card (Axis r) = 25 * 5^r ∧
    full Complex.ofRealHom (board model r) = 93 * (5^r)^2 + 20 * 5^r ∧
    full (Rat.castHom ℂ) (board model r) = 69 * (5^r)^2 + 20 * 5^r := by
  obtain ⟨_,_,_,_,_,_,_,_,tower⟩ := joined_literal
  obtain ⟨n,_,_,e,j,_⟩ := tower r
  rw [board_paired,full_rows,full_rows]
  exact ⟨n,e,j⟩

/-- A named witness, not an arbitrary projection from an existential. -/
theorem literal : witness model := by
  obtain ⟨_,n,e,b,_,_,_,marks,_⟩ := joined_literal
  refine ⟨n,e,?_,?_,?_⟩
  · exact ⟨b.flat,fun i => (b.rows i i).trans (ite_eq_left rfl),
      fun i k h => (b.rows i k).trans (ite_eq_right h)⟩
  · rw [marked_rows,marked_rows]
    exact marks (0,0)
  · intro r
    obtain ⟨m,x,y⟩ := full_named r
    rw [m,x,y]
    ring

end BHT11FifthGap.Explicit
