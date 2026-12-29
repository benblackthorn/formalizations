module

public import Cyc22EraseLiveTernWheel

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary
open LiveTwo (pullMask SplitAction)
open Split (layer)

variable {q : ℂ} {X Y : Finset G}

/-- Normalized unpaired keys and three paired keys with prescribed wheel. -/
structure Facing (X : Finset G) (i : Fin 4) : Prop where
  middle : small X true = mid
  three : (Split.paired X).card = 3
  code : wheel X = band i

theorem row_move (hq : IsPrimitiveRoot q 22) (live : Live q X Y)
    (a : Gate.Step) : Live q (pullMask a X) Y ∧ Feed X Y (pullMask a X) Y := by
  obtain ⟨hr,hit⟩ := LiveTwo.preimage hq live a (1,0)
  have back := back_pull a (1,0) X Y
  rw [stay] at hit back
  exact ⟨(Gate.Root.same_live hr hq hit.1 hit.2.1).mp hit,back⟩

theorem facing (hq : IsPrimitiveRoot q 22) (live : Live q X Y) (a : Aligned X) :
    ∃ (i : Fin 4) (U : Finset G), Live q U Y ∧ Feed X Y U Y ∧ Facing U i := by
  obtain ⟨i,side⟩ := wheel_choice live.1 a
  rcases side with normal|rev
  · exact ⟨i,X,live,id,a.middle,a.three,normal⟩
  obtain ⟨b,p,L,phase⟩ := frame true (-1) 0 (by decide)
  obtain ⟨hit,back⟩ := row_move hq live b
  have map (x : Key) : p x = -x := by rw [phase,neg_one_mul,add_zero]
  refine ⟨i,pullMask b X,hit,back,?_,
    (LiveTwo.key_card p _ _ (LiveTwo.pair_pull L X)).trans a.three,?_⟩
  · ext x
    have pull : x ∈ small (pullMask b X) true ↔ p x ∈ small X true := by
      unfold small
      erw [Finset.mem_sdiff,Finset.mem_sdiff,LiveTwo.layer_pull L,LiveTwo.pair_pull L]
      exact Iff.rfl
    have symm : ∀ k : Key, -k ∈ mid ↔ k ∈ mid := by decide
    erw [pull,map,a.middle]
    exact symm x
  · ext x
    have pull : x ∈ wheel (pullMask b X) ↔ p x ∈ wheel X := by
      unfold wheel
      rw [pull_compl]
      exact Finset.mem_union.trans ((or_congr (LiveTwo.pair_pull L X x)
        (LiveTwo.pair_pull L Xᶜ x)).trans Finset.mem_union.symm)
    erw [pull,map,rev,at_mirror]
    exact Iff.rfl

/-- Gate step translating by the half period. -/
@[expose] def relay : Gate.Step := (1,11)

/-- Pullback of the complementary support by the half-period shift. -/
@[expose] def turn (X : Finset G) := pullMask relay Xᶜ

theorem flip : SplitAction false relay (Equiv.refl Key) := by
  unfold SplitAction
  decide

theorem turn_card (cx : X.card = 11) :
    (layer (turn X) true).card = (layer X true).card := by
  have read (x : Key) : x ∈ layer (turn X) true ↔ x ∈ layer Xᶜ false :=
    LiveTwo.layer_pull flip Xᶜ true x
  rw [show layer (turn X) true = layer Xᶜ false from Finset.ext read]
  exact (size_eleven cx).2.2 true

theorem exchange (hq : IsPrimitiveRoot q 22) (live : Live q X Y) :
    Live q (turn X) (turn Y) ∧ Feed X Y (turn X) (turn Y) := by
  obtain ⟨hr,hit,_⟩ := Fixed.both hq live
  obtain ⟨ht,h⟩ := LiveTwo.preimage hr hit relay relay
  exact ⟨(Gate.Root.same_live ht hq h.1 h.2.1).mp h,
    fun v => back_both (back_pull relay relay Xᶜ Yᶜ v)⟩

theorem opposite (X : Finset G) :
    Split.paired (turn X) = Split.paired Xᶜ ∧ Split.paired (turn X)ᶜ = Split.paired X ∧
    small (turn X) true = small X true := by
  refine ⟨Finset.ext (LiveTwo.pair_pull flip Xᶜ),?_,?_⟩
  · rw [turn,pull_compl,compl_compl]
    exact Finset.ext (LiveTwo.pair_pull flip X)
  · ext x
    have l : x ∈ layer (turn X) true ↔ x ∈ layer Xᶜ false :=
      LiveTwo.layer_pull flip Xᶜ true x
    have r : x ∈ layer (turn X)ᶜ false ↔ x ∈ layer X true := by
      rw [turn,pull_compl,compl_compl]
      exact LiveTwo.layer_pull flip X false x
    erw [central,l,r,central,and_comm]
    exact Iff.rfl

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
