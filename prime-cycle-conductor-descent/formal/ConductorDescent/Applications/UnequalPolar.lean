module

public import ConductorDescent.Applications.UnequalFrame
public import ConductorDescent.Applications.TwinFrame
import Mathlib.Tactic.Abel

/-!
# Substituting signs for binary variables

On each available set replace its incidence variable by
twice that variable minus one. The two offset terms
collapse to the difference of the two norms.
-/

public section

namespace ConductorDescent.Unequal

open Triples
open Progression (Coeffs)
open Twin (corr corr_sub corr_sub_right corr_add corr_add_right)

/-- Twice the indicator of D minus the indicator of the complement of A ∪ X. -/
@[expose]
def signed (A X D : Part) := ink D + ink D - ink (A ∪ X)ᶜ

/-- The directed affine identity on the unsplit incidence variables. -/
@[expose]
def Directed (D A X Z W : Part) : Prop :=
  ∀ t, action A X (ink D) t + action Z A (ink W) t =
    Twin.norm (ink A) t + Twin.norm (ink X) t

variable {D A X Z W : Part}

private theorem signed_mask (h : Disjoint (A ∪ X) D) : Twin.Signs (A ∪ X)ᶜ (signed A X D) := by
  constructor
  · intro i hi
    by_cases hx : i ∈ D
    · left
      simp only [signed, Pi.sub_apply, Pi.add_apply, ink, hx, hi, ite_true]
      decide
    right
    simp only [signed, Pi.sub_apply, Pi.add_apply, ink, hx, hi, ite_true, ite_false]
    decide
  intro i hi
  have hx := Finset.disjoint_left.mp h (not_not.mp (Finset.mem_compl.not.mp hi))
  simp only [signed, Pi.sub_apply, Pi.add_apply, ink, hi, hx, ite_false, add_zero, sub_zero]

private theorem complement (h : Disjoint A X) : ink (A ∪ X)ᶜ = 1 - (ink A + ink X) := by
  rw [← Twin.ink_union h]
  funext i
  by_cases hi : i ∈ A ∪ X <;>
    simp only [ink, Pi.sub_apply, Pi.one_apply, Finset.mem_compl, hi, not_true_eq_false,
      not_false_eq_true, ite_true, ite_false, sub_self, sub_zero]

private theorem offset (h : Disjoint A X) (hm : (A.card : ZMod 5) = 0)
    (hn : (X.card : ZMod 5) = 0) (t : ZMod 29) :
    action A X (ink (A ∪ X)ᶜ) t = Twin.norm (ink X) t - Twin.norm (ink A) t := by
  rw [action, complement h, corr_sub, corr_sub_right, corr_add, corr_add_right,
    ← Twin.opposite 1 (ink A), Twin.corr_one, Twin.corr_one, ink_sum, ink_sum, hm, hn]
  change _ = corr (ink X) (ink X) t - corr (ink A) (ink A) t
  abel

private theorem expansion (A X D : Part) (t : ZMod 29) :
    action A X (signed A X D) t = action A X (ink D) t + action A X (ink D) t -
      action A X (ink (A ∪ X)ᶜ) t := by
  simp only [signed, action, corr_sub, corr_sub_right, corr_add, corr_add_right]
  abel

private theorem mass (A X D : Part) :
    ∑ i, signed A X D i =
      (D.card : ZMod 5) + (D.card : ZMod 5) - ((A ∪ X)ᶜ.card : ZMod 5) := by
  simp only [signed, Pi.add_apply, Pi.sub_apply, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ink_sum]

theorem frame (h : Twin.Aligned D A X Z W) (hd : Directed D A X Z W) :
    Frame A X Z (signed A X D) (signed A Z W) := by
  have hr : (A ∪ Z)ᶜ.card = 19 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint h.second, ZMod.card, h.five, h.right]
  have hl : (A ∪ X)ᶜ.card = 24 - X.card := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint h.first, ZMod.card, h.five]
    omega
  refine ⟨h.five, h.sizes, h.right, h.first, h.second, h.unequal, h.inner, hr, hl,
    signed_mask h.leftFree, signed_mask h.rightFree, ?_, ?_, fun t => ?_⟩
  · rw [mass, hl, h.four]
    rcases h.sizes with hx | hx | hx <;> rw [hx] <;> decide
  · rw [mass, hr, h.last]
    decide
  have ha : (A.card : ZMod 5) = 0 := by rw [h.five]; decide
  have hz : (Z.card : ZMod 5) = 0 := by rw [h.right]; decide
  have hx : (X.card : ZMod 5) = 0 := by
    rcases h.sizes with hx | hx | hx <;> rw [hx] <;> decide
  have hb : signed A Z W = signed Z A W := by rw [signed, signed, Finset.union_comm A Z]
  rw [hb, expansion, expansion, offset h.second.symm hz ha, offset h.first ha hx]
  have he := hd t
  calc
    _ = (action A X (ink D) t + action Z A (ink W) t) +
        (action A X (ink D) t + action Z A (ink W) t) +
        (Twin.norm (ink Z) t - Twin.norm (ink X) t) := by abel
    _ = _ := by rw [he]; abel

end ConductorDescent.Unequal
