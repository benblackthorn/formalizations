module

import Cyc22EraseLiveLabels
public import Cyc22EraseLiveTests
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo.Flat
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary
open Split (tag layer paired)

variable {q : ℂ} {R C : Finset G}

/-- Gate translation by the even lift of the specified key. -/
@[expose] def shift (c : K11) : Gate.Step := (1, tag false c)

/-- Translation of the key field and its inverse. -/
@[expose] def addKey (c : K11) : K11 ≃ K11 where
  toFun x := x+c
  invFun y := y-c
  left_inv x := add_sub_cancel_right x c
  right_inv y := sub_add_cancel y c

theorem physical (c : K11) : SplitAction true (shift c) (addKey c) := by
  have eqn (b : Bool) : ∀ x u : K11, tag b x + tag false u = tag b (x+u) := by
    cases b <;> decide
  intro b x
  change (1 : G) * tag b x + tag false c = tag (if b then true else !true) (x+c)
  rw [one_mul, eqn]
  cases b <;> rfl

theorem fixed (hq : IsPrimitiveRoot q 22) (src : Live q R C) (c : K11) :
    Live q (pullMask (shift c) R) C := by
  let b : Gate.Step := (1,0)
  have keep : pullMask b C = C := by
    ext i
    rw [at_pull]
    change (1 : G)*i + 0 ∈ C ↔ i ∈ C
    rw [one_mul, add_zero]
  have eqn : ((shift c).1 * b.1).val.val = 1 := by
    change ((1 : Gˣ) * 1).val.val = 1
    decide
  have pulled := (preimage hq src (shift c) b).2
  rw [eqn, pow_one, keep] at pulled
  exact pulled

theorem carry (e : EmptyRows R) (c : K11) : EmptyRows (pullMask (shift c) R) := by
  constructor
  · ext k
    erw [pair_pull (physical c), e.1]
    simp
    exact Finset.notMem_empty _
  · ext k
    erw [gap_pull (physical c), e.2]
    simp
    exact Finset.notMem_empty _

theorem translate_sum (R : Finset G) (c : K11) :
    (∑ x ∈ (show Finset K11 from layer (pullMask (shift c) R) true), x) =
      (∑ y ∈ (show Finset K11 from layer R true), y) - ((layer R true).card : K11)*c := by
  have mem (x : K11) : x ∈ layer (pullMask (shift c) R) true ↔ addKey c x ∈ layer R true :=
    layer_pull (physical c) R true x
  calc
    _ = ∑ y ∈ (show Finset K11 from layer R true), (y-c) := by
      refine Finset.sum_bij (fun x _ => addKey c x) (fun x hx => (mem x).mp hx)
        (fun _ _ _ _ eq => (addKey c).injective eq) ?_ ?_
      · intro y hy
        obtain ⟨x,rfl⟩ := (addKey c).surjective y
        exact ⟨x,(mem x).mpr hy,rfl⟩
      · intro x _
        exact (add_sub_cancel_right x c).symm
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rfl

theorem centre (hq : IsPrimitiveRoot q 22) (src : Live q R C)
    (wide : Wide R) (empty : EmptyRows R) :
    ∃ c : K11, Live q (pullMask (shift c) R) C ∧ Wide (pullMask (shift c) R) ∧
      EmptyRows (pullMask (shift c) R) ∧
      (∑ x ∈ (show Finset K11 from layer (pullMask (shift c) R) true), x) = 0 := by
  have card : (layer R true).card = 3 ∨ (layer R true).card = 4 ∨
      (layer R true).card = 5 := by
    obtain ⟨lo, hi⟩ := wide
    exact three_to_five lo hi
  have solve : ∀ t : K11, ∃ c : K11, ((layer R true).card : K11)*c = t := by
    rcases card with h|h|h <;> rw [h] <;> decide
  obtain ⟨c,hc⟩ := solve (∑ x ∈ (show Finset K11 from layer R true), x)
  have keep : (layer (pullMask (shift c) R) true).card = (layer R true).card :=
    key_card (addKey c) _ _ (layer_pull (physical c) R true)
  refine ⟨c,fixed hq src c,?_,carry empty c,?_⟩
  · unfold Wide
    rw [keep]
    exact wide
  · rw [translate_sum, hc, sub_self]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo.Flat
end
