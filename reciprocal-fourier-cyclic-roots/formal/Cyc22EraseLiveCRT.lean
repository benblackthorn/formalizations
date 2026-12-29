module

public import Cyc22Shared93Claim
public import Cyc22EraseSplitCounts
public import Cyc22EraseLiveTwo

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary
open Split (tag layer in_layer)

/-- Eleven-element field for the second-wall calculations. -/
abbrev K11 := Cyc22.Shared93.Key
theorem cancel_scalar : ∀ d z : K11, d ≠ 0 → d*z = 0 → z = 0 := by decide

private theorem mul_tag (b : Bool) :
    ∀ d x : K11, tag true d * tag b x = tag b (d*x) := by
  cases b <;> decide

private theorem add_tag (s b : Bool) :
    ∀ x y : K11, tag b x + tag (!s) y = tag (if b then s else !s) (x+y) := by
  cases s <;> cases b <;> decide

private theorem inv_key : ∀ d : K11, d ≠ 0 → ∃ e : K11, d*e = 1 := by decide

/-- Inverse image of a support under the specified gate action. -/
@[expose] def pullMask (a : Gate.Step) (S : Finset G) : Finset G :=
  Finset.univ.filter (fun j => Gate.act a j ∈ S)

theorem at_pull (a : Gate.Step) (S : Finset G) (j : G) :
    j ∈ pullMask a S ↔ Gate.act a j ∈ S := by simp [pullMask]

theorem undo_pull (a : Gate.Step) (S : Finset G) :
    S = Gate.move a (pullMask a S) :=
  at_image a S _ (fun j => (at_pull a S j).symm)

theorem pull_card (a : Gate.Step) (S : Finset G) : (pullMask a S).card = S.card :=
  (Gate.move_card a (pullMask a S)).symm.trans (congrArg Finset.card (undo_pull a S).symm)

/-- Gate action on split coordinates by a parity choice and a residue permutation. -/
@[expose] def SplitAction (s : Bool) (a : Gate.Step) (p : K11 ≃ K11) : Prop :=
  ∀ (b : Bool) (x : K11), Gate.act a (tag b x) = tag (if b then s else !s) (p x)

theorem lift_slots (s : Bool) (u v : K11) (ne : u ≠ v) :
    ∃ (a : Gate.Step) (p : K11 ≃ K11), p 0 = u ∧ p 1 = v ∧ SplitAction s a p := by
  let d := v-u
  have nz : d ≠ 0 := sub_ne_zero.mpr ne.symm
  obtain ⟨e, he⟩ := inv_key d nz
  have eh : e*d = 1 := (mul_comm _ _).trans he
  have base : tag true 1 = 1 := by decide
  let r : Gˣ := ⟨tag true d, tag true e,
    by erw [mul_tag true d e, he, base], by erw [mul_tag true e d, eh, base]⟩
  let p : K11 ≃ K11 :=
    { toFun := fun x => d*x+u
      invFun := fun y => e*(y-u)
      left_inv := fun x => by
        dsimp only
        rw [add_sub_cancel_right, ← mul_assoc, eh, one_mul]
      right_inv := fun y => by
        dsimp only
        rw [← mul_assoc, he, one_mul, sub_add_cancel] }
  refine ⟨(r,tag (!s) u), p, ?_, ?_, ?_⟩
  · change d*0+u = u
    rw [mul_zero, zero_add]
  · change (v-u)*1+u = v
    rw [mul_one, sub_add_cancel]
  · intro b x
    exact (congrArg (fun z => z + tag (!s) u) (mul_tag b d x)).trans
      (add_tag s b (d*x) u)

variable {s : Bool} {a : Gate.Step} {p : K11 ≃ K11}

theorem layer_pull (L : SplitAction s a p) (S : Finset G) (b : Bool) (x : K11) :
    x ∈ layer (pullMask a S) b ↔ p x ∈ layer S (if b then s else !s) := by
  erw [in_layer, in_layer, at_pull, L b x]

theorem pair_pull (L : SplitAction s a p) (S : Finset G) (x : K11) :
    x ∈ Split.paired (pullMask a S) ↔ p x ∈ Split.paired S := by
  unfold Split.paired
  erw [Finset.mem_inter,Finset.mem_inter,layer_pull L,layer_pull L]
  cases s <;> simp [and_comm] <;> exact Iff.rfl

theorem gap_pull (L : SplitAction s a p) (S : Finset G) (x : K11) :
    x ∈ Split.paired (pullMask a S)ᶜ ↔ p x ∈ Split.paired Sᶜ := by
  have e : (pullMask a S)ᶜ = pullMask a (Sᶜ) := by
    ext i
    rw [Finset.mem_compl, at_pull, at_pull, Finset.mem_compl]
  rw [e, pair_pull L]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
end
