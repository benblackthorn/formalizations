module

public import Cyc22EraseLiveTwinConstant

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary
open Split (layer width smallBit)
open Tern (Three frame)
open LiveTwo (pullMask)

/-- One of two normalized triples for the twin case. -/
@[expose] def basis (ap : Bool) : Three := if ap then ⟨0,1,10⟩ else ⟨1,2,8⟩

/-- Representation by a nonzero dilate of a normalized triple. -/
abbrev TripleChart (U : Finset Key) : Prop :=
  ∃ (ap : Bool) (r : Key), r ≠ 0 ∧
    U = (basis ap).keys.image (fun x => r*x + 4*keySum U)

theorem triple_chart (U : Finset Key) (sz : U.card = 3) : TripleChart U := by
  have normalized : ∀ S : ↥((Finset.univ : Finset Key).powersetCard 3),
      TripleChart S.val := by decide +kernel
  exact normalized ⟨_,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,sz⟩⟩

theorem in_image (p : Key ≃ Key) {f : Key → Key} {S U : Finset Key}
    (rule : ∀ x, p x = f x) (sets : U = S.image f) (x : Key) :
    p x ∈ U ↔ x ∈ S := by
  rw [sets,Finset.mem_image]
  constructor
  · rintro ⟨y,hy,h⟩
    rwa [← p.injective ((rule y).trans h)]
  · exact fun hx => ⟨x,hx,(rule x).symm⟩

theorem choose_axis (X : Finset G) (wide : width X = 5) (two : (Split.paired X).card = 2) :
    ∃ (a : Gate.Step) (ap : Bool),
      (layer (pullMask a X) true).card = 5 ∧ (Split.paired (pullMask a X)).card = 2 ∧
      Tern.small (pullMask a X) true = (basis ap).keys := by
  let s := smallBit X
  have sub : Split.paired X ⊆ layer X s := by
    intro x hx
    rw [Split.paired,Split.vacant,Finset.mem_inter] at hx
    cases s
    · exact hx.1
    · exact hx.2
  have sz : (Tern.small X s).card = 3 := by
    have c : (layer X s).card = 5 := wide
    rw [Tern.small,Finset.card_sdiff_of_subset sub,c,two]
  obtain ⟨ap,r,nz,eqn⟩ := triple_chart _ sz
  obtain ⟨a,p,L,map⟩ := frame s r (4*keySum (Tern.small X s)) nz
  refine ⟨a,ap,(LiveTwo.short_card X L).trans wide,
    (LiveTwo.key_card p _ _ (LiveTwo.pair_pull L X)).trans two,?_⟩
  ext x
  have h : x ∈ Tern.small (pullMask a X) true ↔ p x ∈ Tern.small X s := by
    unfold Tern.small
    erw [Finset.mem_sdiff,Finset.mem_sdiff,LiveTwo.layer_pull L,LiveTwo.pair_pull L]
    exact Iff.rfl
  exact h.trans (in_image p (f := fun y => r*y+4*keySum (Tern.small X s)) map eqn x)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
