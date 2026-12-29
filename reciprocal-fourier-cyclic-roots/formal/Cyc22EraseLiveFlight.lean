module

public import Cyc22EraseLiveSuit

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary
open Split (tag layer)

variable {q : ℂ} {X Y : Finset G}

theorem flight (hq : IsPrimitiveRoot q 22) (src : Live q X Y)
    (r c : Key) (nz : r ≠ 0) :
    ∃ Z : Finset G, Live q X Z ∧ (Split.paired Z).card = (Split.paired Y).card ∧
      (layer Z true).card = (layer Y true).card ∧
      (∀ x : Key, x ∈ layer Z true ↔ r*x+c ∈ layer Y true) ∧
      keySum (layer Y true) = r * keySum (layer Z true) + ((layer Z true).card : Key) * c := by
  have m : ∀ (b : Bool) (d x : Key), tag true d * tag b x = tag b (d*x) := by decide
  have l : ∀ (b : Bool) (x y : Key), tag b x + tag false y = tag b (x+y) := by decide
  obtain ⟨s,rs⟩ :=
    (by decide : ∀ d : Key, d ≠ 0 → ∃ e : Key, d*e = 1) r nz
  have sr : s*r = 1 := (mul_comm _ _).trans rs
  have unit : tag true 1 = 1 := by decide
  let u : Gˣ := ⟨tag true r,tag true s,by erw [m true,rs,unit],by erw [m true,sr,unit]⟩
  let p : Key ≃ Key :=
    { toFun := fun x => r*x+c
      invFun := fun y => s*(y-c)
      left_inv := fun x => by dsimp only; rw [add_sub_cancel_right,← mul_assoc,sr,one_mul]
      right_inv := fun y => by dsimp only; rw [← mul_assoc,rs,one_mul,sub_add_cancel] }
  let b : Gate.Step := (u,tag false c)
  have act : LiveTwo.SplitAction true b p := by
    intro bit x
    have e := (congrArg (fun z => z + tag false c) (m bit r x)).trans (l bit (r*x) c)
    cases bit <;> exact e
  let a : Gate.Step := (1,0)
  obtain ⟨hr,hit⟩ := LiveTwo.preimage hq src a b
  have ident : LiveTwo.pullMask a X = X := by
    ext j
    have eqn : Gate.act a j = j := by
      change (1 : G)*j+0 = j
      rw [one_mul,add_zero]
    rw [LiveTwo.at_pull,eqn]
  rw [ident] at hit
  let Z := LiveTwo.pullMask b Y
  have read (x : Key) : x ∈ layer Z true ↔ p x ∈ layer Y true :=
    LiveTwo.layer_pull act Y true x
  refine ⟨Z,(Gate.Root.same_live hr hq hit.1 hit.2.1).mp hit,
    LiveTwo.key_card p _ _ (LiveTwo.pair_pull act Y),LiveTwo.key_card p _ _ read,read,?_⟩
  have sum : (∑ x ∈ (show Finset Key from layer Z true), (r*x+c)) =
      ∑ y ∈ (show Finset Key from layer Y true), y := by
    refine Finset.sum_bij (fun x _ => p x) (fun x h => (read x).mp h)
      (fun _ _ _ _ e => p.injective e) ?_ (fun _ _ => rfl)
    intro y hy
    obtain ⟨x,rfl⟩ := p.surjective y
    exact ⟨x,(read x).mpr hy,rfl⟩
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at sum
  exact sum.symm

theorem centre (hq : IsPrimitiveRoot q 22) (src : Live q X Y)
    (four : (layer Y true).card = 4) :
    ∃ Z : Finset G, Live q X Z ∧ (Split.paired Z).card = (Split.paired Y).card ∧
      (layer Z true).card = 4 ∧ keySum (layer Z true) = 0 := by
  obtain ⟨Z,live,keep,same,_,sum⟩ := flight hq src 1 (3*keySum (layer Y true)) (by decide)
  refine ⟨Z,live,keep,same.trans four,?_⟩
  rw [one_mul,same,four,← mul_assoc,show ((4 : ℕ) : Key)*3 = 1 by decide,one_mul] at sum
  exact add_right_cancel ((zero_add _).trans sum).symm

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
end
