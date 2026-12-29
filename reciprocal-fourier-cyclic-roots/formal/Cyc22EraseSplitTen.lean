module

public import Cyc22EraseSplitPacking

public section

/- Remove all width-two possibilities at k=10, including reversed
   originals. No assumption on time-key overlap is necessary. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

theorem no_dyad (hq : IsPrimitiveRoot q 22) (cv : V.card = 10) (cw : (Aᶜ).card = 10)
    (one : ExactSupport x V) (two : ExactSupport (wave q x) Aᶜ)
    (wide : width V = 2) (empty : (paired Aᶜ).card = 0) : False := by
  let b := smallBit V
  change (layer V b).card = 2 at wide
  obtain ⟨s,t,ne,pair⟩ := Finset.card_eq_two.mp wide
  have halves := other_bit V b
  have holes : ((layer V (!b))ᶜ).card = 3 := by
    rw [Finset.card_compl,Fintype.card_fin]
    have eight : (layer V (!b)).card = 8 := by linarith only [halves,wide,cv]
    rw [eight]
  have partitionA := partition A
  change (shared A).card = 0 at empty
  have available : 0 < (vacant A).card := by linarith only [partitionA,cw,empty]
  obtain ⟨h,vh⟩ := Finset.card_pos.mp available
  let f := Dyad.spectrum q Aᶜ h
  have sc : Dyad.Scales f := fun a c eqn r => Dyad.orbit hq Aᶜ h a c eqn r
  refine Dyad.no_three sc ne holes ?_
  intro l
  erw [Finset.mem_compl]
  exact Dyad.missing_iff (A := A) hq one two empty b s t ne pair h vh l

theorem sparse_three (hq : IsPrimitiveRoot q 22) (nx : x ≠ 0)
    (law : Law (primal q) x) (size : V.card < 11)
    (one : ExactSupport x V) (two : ExactSupport (wave q x) Aᶜ) :
    V.card = 10 ∧ (Three V Aᶜ ∨ Three Aᶜ V) := by
  obtain ⟨ten,r⟩ := sparse_shape (A := A) hq nx law size one two
  have cw := (sizes (A := A) law one two).symm.trans ten
  refine ⟨ten,?_⟩
  unfold Hard at r
  rcases r with (⟨w,_,e⟩ | shape) | (⟨w,_,e⟩ | shape)
  · exact (no_dyad (A := A) hq ten cw one two w e).elim
  · exact Or.inl shape
  · obtain ⟨oy,back⟩ := across_support (A := A) hq one two
    have ct : ((freqZeros V)ᶜ).card = 10 := by
      have card := Fintype.card_congr (reflectedComplement V)
      have gc : Fintype.card G = 22 := ZMod.card 22
      rw [Fintype.card_coe,Fintype.card_coe,Finset.card_compl,gc,ten] at card
      rw [Finset.card_compl,gc,card]
    have ep : (paired (freqZeros V)ᶜ).card = 0 := (pair_card V).trans e
    exact (no_dyad (A := freqZeros V) hq cw ct oy back w ep).elim
  · exact Or.inr shape

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
end
