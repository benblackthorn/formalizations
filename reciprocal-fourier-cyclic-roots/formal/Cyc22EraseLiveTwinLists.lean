module

public import Cyc22EraseLiveTwinWheels

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
  renaming K → Rim

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators Classical
open Split (layer)
open Tern (wheel apart)

variable {X : Finset G} {ap : Bool}

theorem gaps (X : Finset G) :
    Disjoint (Split.paired X) (Tern.small X true) ∧
      Disjoint (Split.paired Xᶜ) (Tern.small X true) := by
  refine ⟨Finset.disjoint_left.mpr ?_,Finset.disjoint_left.mpr ?_⟩
  · exact fun _ h l => (Finset.mem_sdiff.mp l).2 h
  · intro x yes both
    erw [Tern.central] at both
    rw [Split.paired,Split.vacant,Finset.mem_inter,bit_compl,bit_compl,Finset.mem_compl,
        Finset.mem_compl] at yes
    exact yes.2 both.1

private theorem full_moment {P R M : Finset Key}
    (sep : Disjoint P R) (g : Disjoint P M) (h : Disjoint R M)
    (z : keySum M = 0) (m : RowMoment (P ∪ M) (R ∪ M)) :
    2 * squares M + squares (P ∪ R) + (keySum (P ∪ R))^2 = 0 := by
  simp only [RowMoment,squares,keySum,Finset.sum_union g,Finset.sum_union h] at m
  unfold keySum at z
  rw [z,add_zero,add_zero] at m
  simp only [squares,keySum,Finset.sum_union sep]
  calc
    _ = ((∑ x ∈ R,x^2) + ∑ x ∈ M,x^2) + ((∑ x ∈ P,x^2) + ∑ x ∈ M,x^2) +
        ((∑ x ∈ R,x) + ∑ x ∈ P,x)^2 := by ring
    _ = _ := m

theorem select (cx : X.card = 11) (two : (Split.paired X).card = 2)
    (smallSet : Tern.small X true = (basis ap).keys)
    (mom : RowMoment (layer X true) (layer Xᶜ false)) :
    ∃ i : Rim, (Tern.small X true = (core i).keys ∧ wheel X = (order i).keys) ∨
      (Tern.small X true = Tern.mirror (core i).keys ∧ wheel X = Tern.mirror (order i).keys) := by
  have cnt : (wheel X).card = 4 := by
    have sum : (∑ _ ∈ wheel X, (1 : ℕ)) =
        (∑ _ ∈ Split.paired X, (1 : ℕ)) + (∑ _ ∈ Split.paired Xᶜ, (1 : ℕ)) := by
      rw [wheel,Finset.sum_union (apart X)]
    simpa [(size_eleven cx).2.1,two] using sum
  have fits : wheel X ⊆ (basis ap).keysᶜ := by
    intro x hx
    erw [Finset.mem_compl,← smallSet]
    exact (Finset.mem_union.mp hx).elim
      (fun p => Finset.disjoint_left.mp (gaps X).1 p)
      (fun p => Finset.disjoint_left.mp (gaps X).2 p)
  rw [smallSet]
  apply listed ap _ (Finset.mem_powersetCard.mpr ⟨fits,cnt⟩)
  have z : keySum (Tern.small X true) = 0 := by rw [smallSet,centers]
  obtain ⟨l,r⟩ := regions_raw X
  obtain ⟨g,h⟩ := gaps X
  rw [l,r] at mom
  rw [← smallSet]
  exact full_moment (apart X) g h z mom

theorem decoded {i : Rim} (P : (Split.paired X).card = 2)
    (eqn : wheel X = (order i).keys) : Decode i (Split.paired X) (Split.paired Xᶜ) := by
  have e : (order i).keys \ Split.paired X = Split.paired Xᶜ := by
    rw [← eqn]
    ext x
    erw [Finset.mem_sdiff,wheel,Finset.mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,
      fun r => ⟨Or.inr r,fun p => Finset.disjoint_left.mp (apart X) p r⟩⟩
  have sub : Split.paired X ⊆ (order i).keys := by
    rw [← eqn]
    exact fun _ h => Finset.mem_union.mpr (Or.inl h)
  have u := decode i _ (Finset.mem_powersetCard.mpr ⟨sub,P⟩)
  rwa [e] at u

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
