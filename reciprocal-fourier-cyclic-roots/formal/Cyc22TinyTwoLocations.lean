module

public import Cyc22EraseFourPairBits
public import Cyc22TinyTwoNormalize
public import Cyc22EraseSplitMeasure

public section

open Cyc22.Shared93 renaming Key → Z

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Tiny.Original
open scoped BigOperators Classical

open Cyc22Tiny11.TwoHits

variable {A V : Finset G}

theorem paired_iff (S : Finset G) (d : Bool) (j : Key) :
    j ∈ paired S ↔ j ∈ layer S d ∧ j ∈ layer S (!d) := by
  cases d <;> simp [paired,vacant,and_comm]

private theorem pick_two {S : Finset Key} (size : S.card = 2) :
    ∃ b c : Key, b ∈ S ∧ c ∈ S ∧ b ≠ c ∧ ∀ a, a ∈ S → a=b ∨ a=c := by
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < S.card by rw [size]; decide)
  have step := Finset.card_erase_add_one hb
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < (S.erase b).card by linarith only [step,size])
  obtain ⟨cb,cm⟩ := Finset.mem_erase.mp hc
  have tail := Finset.card_erase_add_one hc
  refine ⟨b,c,hb,cm,Ne.symm cb,?_⟩
  intro a ha
  by_cases ab : a=b
  · exact Or.inl ab
  right
  by_contra ac
  have alive := Finset.card_pos.mpr (show ((S.erase b).erase c).Nonempty from
    ⟨a,Finset.mem_erase.mpr ⟨ac,Finset.mem_erase.mpr ⟨ab,ha⟩⟩⟩)
  linarith only [tail,step,size,alive]

theorem locations (d : Bool) (small : (layer V d).card = 3)
    (hit : (paired V).card = 2) :
    ∃ a b c : Z, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ layer V d = {a,b,c} ∧
      a ∈ layer V d ∧ a ∉ layer V (!d) := by
  obtain ⟨b,c,hb,hc,bc,cover⟩ := pick_two hit
  have sb := ((paired_iff V d b).mp hb).1
  have sc := ((paired_iff V d c).mp hc).1
  have cm : c ∈ (layer V d).erase b := Finset.mem_erase.mpr ⟨Ne.symm bc,sc⟩
  have step := Finset.card_erase_add_one sb
  have tail := Finset.card_erase_add_one cm
  obtain ⟨a,ha⟩ := Finset.card_pos.mp
    (show 0 < (((layer V d).erase b).erase c).card by linarith only [tail,step,small])
  obtain ⟨ac,hm⟩ := Finset.mem_erase.mp ha
  obtain ⟨ab,sa⟩ := Finset.mem_erase.mp hm
  refine ⟨a,b,c,ab,ac,bc,Quartic.three_set small sa sb sc ab ac bc,sa,?_⟩
  intro long
  exact (cover a ((paired_iff V d a).mpr ⟨sa,long⟩)).elim ab ac

theorem holes (ten : V.card = 10) (hit : (paired V).card = 2) :
    (paired (Vᶜ)).card = 3 := by
  have h : (paired (Vᶜ)).card + ((Vᶜ)ᶜ).card = 11 + (paired ((Vᶜ)ᶜ)).card :=
    partition (Vᶜ)
  simp only [compl_compl] at h
  linarith only [h,ten,hit]

theorem vacant_key (ten : (Aᶜ).card = 10) :
    ∃ k : Z, k ∈ vacant A := by
  have h : (vacant A).card + (Aᶜ).card = 11 + (paired (Aᶜ)).card := partition A
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < (vacant A).card by omega)
  exact ⟨k,hk⟩

/-- Boolean indicator of the even layer of the support complement. -/
@[expose] def mask (A : Finset G) (j : Z) := decide (j ∈ layer (Aᶜ) false)

theorem nonconstant_mask (ten : (Aᶜ).card = 10) (wide : width (Aᶜ) = 5)
    (noPairs : (paired (Aᶜ)).card = 0) {k : Z} (hk : k ∈ vacant A) :
    SplitMask (moveMask (mask A) k) := by
  have widths := split_card (Aᶜ)
  have pos : 0 < (layer (Aᶜ) false).card ∧ 0 < (layer (Aᶜ) true).card := by
    change (layer (Aᶜ) (smallBit (Aᶜ))).card = 5 at wide
    cases u : smallBit (Aᶜ) <;> rw [u] at wide <;> constructor <;> linarith only [widths,ten,wide]
  obtain ⟨i,hi⟩ := Finset.card_pos.mp pos.1
  obtain ⟨j,hj⟩ := Finset.card_pos.mp pos.2
  have off := Disjoint.other_zero (A := A) noPairs true j hj
  have no : j ∉ layer (Aᶜ) false := by
    intro err
    exact (Finset.mem_compl.mp ((in_layer _ _ _).mp err)) off
  have dead (d : Bool) : k ∉ layer (Aᶜ) d := by
    intro hit
    have was : k ∈ layer A d := by
      have both : k ∈ layer A false ∧ k ∈ layer A true := Finset.mem_inter.mp hk
      cases d
      · exact both.1
      · exact both.2
    exact (Finset.mem_compl.mp ((in_layer _ _ _).mp hit)) ((in_layer _ _ _).mp was)
  have ik : (i : Z) ≠ k := fun h => dead false (h ▸ hi)
  have jk : (j : Z) ≠ k := fun h => dead true (h ▸ hj)
  let i₀ : Z := i
  let j₀ : Z := j
  refine ⟨i₀-k,j₀-k,sub_ne_zero.mpr ik,sub_ne_zero.mpr jk,?_⟩
  unfold moveMask
  rw [sub_add_cancel,sub_add_cancel]
  simp only [mask,ne_eq,decide_eq_decide]
  exact fun h => no (h.mp hi)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Tiny.Original
end
