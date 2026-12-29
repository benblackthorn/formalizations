module

public import Cyc22EraseLiveTernFrame
public import Cyc22EraseLiveTernVeto

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary
open Split (layer)
open LiveTwo (pullMask)
open Deck (face complete)

variable {q : ℂ} {X Y : Finset G}

theorem stay (X : Finset G) : pullMask (1,0) X = X := by
  ext x
  have same : Gate.act (1,0) x = x := by
    change (1 : G)*x+0 = x
    rw [one_mul,add_zero]
  rw [LiveTwo.at_pull,same]

theorem along (hq : IsPrimitiveRoot q 22) (src : Live q X Y) (r c : Key) (nz : r ≠ 0) :
    ∃ V : Finset G, Live q X V ∧ Feed X Y X V ∧ (Split.paired V).card = (Split.paired Y).card ∧
      (layer V true).card = (layer Y true).card ∧
      (∀ x : Key, x ∈ layer V true ↔ r*x+c ∈ layer Y true) ∧
      (∀ x : Key, x ∈ layer Vᶜ false ↔ r*x+c ∈ layer Yᶜ false) ∧
      keySum (layer Y true) = r * keySum (layer V true) + ((layer V true).card : Key) * c := by
  obtain ⟨b,p,L,eqn⟩ := frame true r c nz
  obtain ⟨hr,hit⟩ := LiveTwo.preimage hq src (1,0) b
  have feed := back_pull (1,0) b X Y
  rw [stay] at hit feed
  let V := pullMask b Y
  have read (x : Key) : x ∈ layer V true ↔ p x ∈ layer Y true :=
    LiveTwo.layer_pull L Y true x
  refine ⟨V,(Gate.Root.same_live hr hq hit.1 hit.2.1).mp hit,feed,
    LiveTwo.key_card p _ _ (LiveTwo.pair_pull L Y),LiveTwo.key_card p _ _ read,?_,?_,?_⟩
  · intro x
    rw [← eqn]
    exact read x
  · intro x
    change x ∈ layer (pullMask b Y)ᶜ false ↔ _
    rw [pull_compl,← eqn]
    exact LiveTwo.layer_pull L Yᶜ false x
  · have sum : (∑ x ∈ (show Finset Key from layer V true), (r*x+c)) =
        ∑ y ∈ (show Finset Key from layer Y true), y := by
      refine Finset.sum_bij (fun x _ => p x) (fun x h => (read x).mp h)
        (fun _ _ _ _ e => p.injective e) ?_ (fun x _ => (eqn x).symm)
      intro y hy
      obtain ⟨x,rfl⟩ := p.surjective y
      exact ⟨x,(read x).mpr hy,rfl⟩
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at sum
    exact sum.symm

theorem one_face (hq : IsPrimitiveRoot q 22) (src : Live q X Y) (col : (layer Y true).card = 4) :
    ∃ (i : Fin 4) (V : Finset G), Live q X V ∧ Feed X Y X V ∧
      (Split.paired V).card = (Split.paired Y).card ∧ (layer V true).card = 4 ∧
      layer V true = (face i).keys ∧ keySum (layer V true) = 0 := by
  obtain ⟨U,live,f,keep,same,_,_,sum⟩ := along hq src 1 (3*keySum (layer Y true)) (by decide)
  rw [one_mul,same,col,← mul_assoc,show ((4 : ℕ) : Key)*3 = 1 by decide,one_mul] at sum
  have zero : keySum (layer U true) = 0 := add_right_cancel ((zero_add _).trans sum).symm
  obtain ⟨i,r,nz,standard⟩ := Deck.complete _ (same.trans col) zero
  obtain ⟨V,lv,g,reps,card,read,_,eqn⟩ := along hq live r 0 nz
  rw [zero,mul_zero,add_zero] at eqn
  refine ⟨i,V,lv,fun h => f (g h),reps.trans keep,card.trans (same.trans col),?_,
    cancel _ _ nz eqn.symm⟩
  ext x
  erw [read,add_zero,standard,(face i).mul_in nz x]
  exact Iff.rfl

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
