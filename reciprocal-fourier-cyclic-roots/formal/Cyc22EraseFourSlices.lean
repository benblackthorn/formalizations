module

public import Cyc22EraseFourRankThree
public import Cyc22EraseFourReseat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound Recover

/-- The short shore has one common key in either facing. -/
theorem slices (p : LayerPair) (l : p.1.card = 4) (r : p.2.card = 4)
    (one : (p.2 ∩ p.1).card = 1) : ∃ c a b d, Slots p c a b d := by
  have size := Finset.card_inter_add_card_sdiff p.2 p.1
  rw [r, one, Nat.add_comm] at size
  have three : (p.2 \ p.1).card = 3 :=
    Nat.add_right_cancel
        (show (p.2 \ p.1).card + 1 = 3 + 1 from size)
  obtain ⟨c, ec⟩ := Finset.card_eq_one.mp one
  obtain ⟨a, b, d, ab, ad, bd, e⟩ := Finset.card_eq_three.mp three
  have hc : c ∈ p.2 ∩ p.1 := by rw [ec]; exact Finset.mem_singleton_self _
  have outside (t : Key) (ht : t ∈ ({a,b,d} : Finset Key)) : t ∉ p.1 :=
    (Finset.mem_sdiff.mp (show t ∈ p.2 \ p.1 by rw [e]; exact ht)).2
  refine ⟨c,a,b,d,l,(Finset.mem_inter.mp hc).2,?_,
    outside a (by simp),outside b (by simp),outside d (by simp),ab,ad,bd⟩
  ext i
  rw [Finset.mem_insert, ← e]
  constructor
  · intro hi
    by_cases m : i ∈ p.1
    · have u : i ∈ p.2 ∩ p.1 := Finset.mem_inter.mpr ⟨hi,m⟩
      rw [ec] at u
      exact Or.inl (Finset.mem_singleton.mp u)
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hi,m⟩)
  · rintro (rfl | rest)
    · exact (Finset.mem_inter.mp hc).1
    · exact (Finset.mem_sdiff.mp rest).1

theorem both_slices (p : LayerPair) (l : p.1.card = 4) (r : p.2.card = 4)
    (three : (p.2 \ p.1).card = 3) (s : Bool) :
    ∃ c a b d, Slots (facing s p) c a b d := by
  have size := Finset.card_inter_add_card_sdiff p.2 p.1
  rw [three, r] at size
  have one : (p.2 ∩ p.1).card = 1 :=
    Nat.add_right_cancel
        (show (p.2 ∩ p.1).card + 3 = 1 + 3 from size)
  cases s
  · apply slices p.swap r l
    change (p.1 ∩ p.2).card = 1
    rw [Finset.inter_comm, one]
  · exact slices p l r one

/-- Choose the *long* bit of the actual seven-plus-four mask. -/
theorem narrow (V : Finset G) (size : V.card = 11)
    (m : minoritySize V = 4) (triple : doubled V = 3) :
    ∃ k : Bool, ∀ s : Bool, ∃ c a b d, Slots (facing s (Chi.observe k V)) c a b d := by
  have long : ∃ k : Bool, (Split.layer V k).card = 7 ∧ (Split.layer V (!k)).card = 4 := by
    have both := Split.split_card V
    rw [size] at both
    unfold minoritySize at m
    rcases le_total (Split.layer V false).card (Split.layer V true).card with e | e
    · rw [min_eq_left e] at m
      rw [m] at both
      exact ⟨true, Nat.add_left_cancel
        (show 4 + (Split.layer V true).card = 4 + 7 from both.symm), m⟩
    · rw [min_eq_right e] at m
      rw [m] at both
      exact ⟨false, Nat.add_right_cancel
        (show (Split.layer V false).card + 4 = 7 + 4 from both.symm), m⟩
  obtain ⟨k,h,t⟩ := long
  have first : (Chi.observe k V).1.card = 4 := by
    change ((Split.layer V k)ᶜ).card = 4
    rw [Finset.card_compl, h]; decide
  have third := (put_sizes k (Chi.observe k V)).2.2
  rw [restore, triple] at third
  exact ⟨k, both_slices (Chi.observe k V) first t third.symm⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
end
