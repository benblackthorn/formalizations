module

public import Cyc22EraseLiveTernBack
public import Cyc22EraseLiveTernTop

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary
open Split (layer width smallBit tag)
open LiveTwo (pullMask)

theorem frame (s : Bool) (r c : Key) (nz : r ≠ 0) :
    ∃ (a : Gate.Step) (p : Key ≃ Key), LiveTwo.SplitAction s a p ∧
      ∀ x : Key, p x = r*x+c := by
  obtain ⟨d,h⟩ := (by decide : ∀ r : Key, r ≠ 0 → ∃ d : Key, r*d = 1) r nz
  have e : d*r = 1 := (mul_comm _ _).trans h
  have m : ∀ (b : Bool) (d x : Key), tag true d * tag b x = tag b (d*x) := by decide
  have add : ∀ (b : Bool) (x y : Key),
      tag b x + tag (!s) y = tag (if b then s else !s) (x+y) := by cases s <;> decide
  have unit : tag true 1 = 1 := by decide
  let u : Gˣ := ⟨tag true r,tag true d,by erw [m true,h,unit],by erw [m true,e,unit]⟩
  let p : Key ≃ Key :=
    { toFun := fun x => r*x+c
      invFun := fun y => d*(y-c)
      left_inv := fun x => by dsimp only; rw [add_sub_cancel_right,← mul_assoc,e,one_mul]
      right_inv := fun y => by dsimp only; rw [← mul_assoc,h,one_mul,sub_add_cancel] }
  refine ⟨(u,tag (!s) c),p,?_,fun _ => rfl⟩
  intro b x
  exact (congrArg (fun z => z + tag (!s) c) (m b r x)).trans (add b (r*x) c)

/-- Unpaired keys in a chosen parity layer. -/
abbrev small (X : Finset G) (s : Bool) := layer X s \ Split.paired X

theorem choose_axis (X : Finset G) (wide : width X = 5) (triple : (Split.paired X).card = 3) :
    ∃ a : Gate.Step,
      (layer (pullMask a X) true).card = 5 ∧ (Split.paired (pullMask a X)).card = 3 ∧
      small (pullMask a X) true = {1,10} := by
  let s := smallBit X
  have all : Split.paired X ⊆ layer X s := by
    intro x hx
    rw [Split.paired,Split.vacant,Finset.mem_inter] at hx
    cases s
    · exact hx.1
    · exact hx.2
  have cnt : (small X s).card = 2 := by
    have c : (layer X s).card = 5 := wide
    rw [small,Finset.card_sdiff_of_subset all,c,triple]
  obtain ⟨u,v,ne,both⟩ := Finset.card_eq_two.mp cnt
  let r := 6*(u-v)
  let c := 6*(u+v)
  have eqs : r ≠ 0 ∧ r*1+c = u ∧ r*10+c = v :=
    (by decide : ∀ i j : Key, i ≠ j →
      6*(i-j) ≠ 0 ∧ 6*(i-j)*1+6*(i+j) = i ∧ 6*(i-j)*10+6*(i+j) = j) u v ne
  obtain ⟨a,p,L,item⟩ := frame s r c eqs.1
  have l : p 1 = u := (item 1).trans eqs.2.1
  have d : p 10 = v := (item 10).trans eqs.2.2
  refine ⟨a,(LiveTwo.short_card X L).trans wide,
    (LiveTwo.key_card p _ _ (LiveTwo.pair_pull L X)).trans triple,?_⟩
  ext x
  have read : x ∈ small (pullMask a X) true ↔ p x ∈ small X s := by
    unfold small
    erw [Finset.mem_sdiff, Finset.mem_sdiff, LiveTwo.layer_pull L, LiveTwo.pair_pull L]
    exact Iff.rfl
  erw [read,both,← l,← d]
  erw [Finset.mem_insert, Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton]
  exact or_congr p.injective.eq_iff p.injective.eq_iff

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
