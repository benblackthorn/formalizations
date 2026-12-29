module

public import BHT11ShiftSeed
public import BHC5BalanceTensor
public import BHP3LevelCross
import BHT11ShiftGram
import BHT11ShiftLevel

public section

attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

/-! Reconstructed order-25 candidate only. Neither an archived-input
identification nor a numerical rank assertion. -/
open Butson.FourierLetter Butson.SheetMeasure
namespace Butson.ShiftChart.Swap

/-- Exchange three and four in the field of five elements. -/
@[expose] def flip34 (s : F) : F := if s = 3 then 4 else if s = 4 then 3 else s

theorem twice (s : F) : flip34 (flip34 s) = s := by
  by_cases h : s = 3
  · subst s
    by_cases e : (4 : F) = 3 <;> simp [flip34, e]
  by_cases j : s = 4
  · subst s
    simp [flip34, h]
  simp [flip34, h, j]

/-- The transposition of three and four as a permutation equal to its inverse. -/
@[expose] def swap34 : Equiv.Perm F where
  toFun := flip34
  invFun := flip34
  left_inv := twice
  right_inv := twice

/-- Use this transposition in block four and the identity in every other block. -/
@[expose] def perm (k : F) : Equiv.Perm F :=
  if k = 4 then swap34 else Equiv.refl F

/-- Vanishing additive offsets on all pairs of blocks. -/
@[expose] def zeroD : F → F → F := Function.const F (Function.const F 0)

/-- Order-25 seed with zero offsets and the transposition in block four. -/
@[expose] noncomputable def matrix (ξ : ℂ) : Matrix Axis Axis ℂ := seed ξ perm zeroD

theorem perm_apply (k s : F) :
    perm k s = if k = 4 then (if s = 3 then 4 else if s = 4 then 3 else s) else s := by
  by_cases h : k = 4
  · simp only [perm, ite_eq_left h]; rfl
  · simp only [perm, ite_eq_right h]; rfl

theorem physical {ξ : ℂ} (hz : IsPrimitiveRoot ξ 5) :
    Fintype.card Axis = 25 ∧ (∀ i j, matrix ξ i j ^ 5 = 1) ∧
      Physical.Balanced (matrix ξ) ∧ IsLeast (BHP3Rect.Level.attainable (matrix ξ)) 5 :=
  ⟨order, entries hz perm zeroD, balanced hz perm zeroD, least hz perm zeroD⟩

end Butson.ShiftChart.Swap
