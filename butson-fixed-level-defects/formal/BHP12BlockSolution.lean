module

public import BHP12BlockPowers

import BHP12KeyRateInput
import BHP12KeyTransfer
import BHP12RatesSolution

public section

/- Both limits and the optimizer concern the same row-keyed seed.
   Every competitor is transported, not only the displayed one. -/
noncomputable section
namespace BHP12Block
open BHP12Maximum BHP12Maximum.KeyFirst
open BHP3Rect.Numbered (rows)
open Butson.SheetMeasure.Moments (tensor)
open Butson.LinearDephase (anchored)
open Butson.ShiftChart.BaseComparison (exceptional)

variable {K : Type} [Field K]

theorem full_read (σ : K →+* ℂ) (A : Array25) (r : ℕ) :
    full σ A r = Module.finrank K (rows σ (tensor r A)) := by
  have e : equations σ A r = (rows σ (tensor r A) : Set _) := rfl
  rw [full, e, Submodule.span_eq]

theorem marked_read (σ : K →+* ℂ) (A : Array25) (r : ℕ) :
    markedDim σ A r = Module.finrank K ↥(rows σ (tensor r A) ⊓ anchored K (zeroWord r)) := by
  let T := rows σ (tensor r A) ⊓ anchored K (zeroWord r)
  have e : Submodule.span K (T : Set _) = T := by rw [Submodule.span_eq]
  exact congrArg (fun U : Submodule K (Matrix (Word r) (Word r) K) => Module.finrank K ↥U) e

theorem every_tuple (σ : K →+* ℂ) (π : Tuple) (r : ℕ) :
    full σ (board π) r = Module.finrank K (rows σ (tensor r (indexed π))) ∧
    markedDim σ (board π) r =
      Module.finrank K ↥(rows σ (tensor r (indexed π)) ⊓ anchored K (zeroWord r)) := by
  have ne : (Fintype.card Axis : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [full_read, marked_read]
  exact ranks σ (pow_ne_zero r (inv_ne_zero ne))
    (inverses π r (indexed π) (Or.inl rfl)) (inverses π r (board π) (Or.inr rfl))
    (flipWord r) (Equiv.refl _) (word_relation π r) (zeroWord r) (at_origin r) rfl

theorem tuple_ranks (σ : K →+* ℂ) (π : Tuple) :
    full σ (board π) = fullRank σ (column π) ∧
    markedDim σ (board π) = firstRank σ (column π) :=
  ⟨funext fun r => (every_tuple σ π r).1.trans (full_rank (indexed_agrees π) σ r),
   funext fun r => (every_tuple σ π r).2.trans (first_rank (indexed_agrees π) σ r)⟩

theorem distinguished_ranks (σ : K →+* ℂ) :
    full σ J = BHP12Rates.fullRank σ ∧ markedDim σ J = BHP12Rates.firstRank σ := by
  rw [marked_eq]
  obtain ⟨h,k⟩ := RateInput.rank_functions indexed_marked σ
  exact ⟨(funext fun r => (every_tuple σ exceptional r).1).trans h,
    (funext fun r => (every_tuple σ exceptional r).2).trans k⟩

theorem gap (π : Tuple) : density (board π) = fullGap (column π) := by
  funext r
  unfold density fullGap
  rw [(tuple_ranks Complex.ofRealHom π).1, (tuple_ranks (Rat.castHom ℂ) π).1]

theorem optimum : maximal := by
  obtain ⟨m,top,all⟩ := indexed_maximum
  refine ⟨m, ?_, fun π => ?_⟩
  · rw [marked_eq, gap, ← BHP12Maximum.KeyFirst.read (indexed_agrees exceptional)]
    exact top
  · rw [gap, ← BHP12Maximum.KeyFirst.read (indexed_agrees π)]
    exact all π

theorem readout : claim := by
  obtain ⟨a,b⟩ := distinguished_ranks Complex.ofRealHom
  obtain ⟨c,d⟩ := distinguished_ranks (Rat.castHom ℂ)
  obtain ⟨x,y,z,w⟩ := BHP12Rates.Solution.rates_only
  unfold claim
  rw [a,b,c,d]
  exact ⟨x,y,z,w,optimum⟩

end BHP12Block
