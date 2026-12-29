module

public import Cyc22EraseSplitVacant
public import Cyc22EraseSplitCounts

public import Cyc22EraseSquareCap
public import Cyc22EraseSplitKernel
public import Cyc22EraseNeighbourLines

public section

/- Only the two actual capacities are used. No support condition
   on a single kernel vector or on a family of vectors is supplied. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
open scoped Classical
open Cyc22.Rect.Grading.Over

variable {q : ℂ} {A V : Finset G}

theorem fitted_cross (ca : A.card = 11) (cv : V.card = 11)
    (fit : Cyc22.Rect.Grading.fitsBoth (A,V)) :
    (∀ b, (Split.paired A).card ≤ (Split.layer V b).card) ∧
    (∀ b, (Split.paired V).card ≤ (Split.layer A b).card) := by
  have a := read_form false (Split.layer A false) (Split.layer A true)
  have v := read_form false (Split.layer V false) (Split.layer V true)
  rw [render] at a v
  simp only [Cyc22.Rect.Grading.fitsBoth,a.1,v.1,a.2.2,v.2.2,ca,cv,max_self] at fit
  change max (Split.layer A false).card (Split.layer A true).card + (Split.paired V).card ≤ 11 ∧
    max (Split.layer V false).card (Split.layer V true).card + (Split.paired A).card ≤ 11 at fit
  have sa := Split.split_card A
  have sv := Split.split_card V
  have squeeze {x y n : ℕ} (bound : max x y + n ≤ 11) (total : x + y = 11) :
      n ≤ x ∧ n ≤ y := by
    have lo := (Nat.add_le_add_right (le_max_left x y) n).trans bound
    have hi := (Nat.add_le_add_right (le_max_right x y) n).trans bound
    rw [← total] at lo hi
    rw [Nat.add_comm x y] at hi
    exact ⟨Nat.le_of_add_le_add_left hi, Nat.le_of_add_le_add_left lo⟩
  have vs := squeeze fit.2 (sv.symm.trans cv)
  have as_ := squeeze fit.1 (sa.symm.trans ca)
  constructor
  · intro b
    cases b
    · exact vs.1
    · exact vs.2
  · intro b
    cases b
    · exact as_.1
    · exact as_.2

theorem size_eleven {A : Finset G} (ca : A.card = 11) :
    (Aᶜ).card = 11 ∧ (Split.paired Aᶜ).card = (Split.paired A).card ∧
    ∀ b : Bool, (Split.layer Aᶜ (!b)).card = (Split.layer A b).card := by
  have gc : Fintype.card G = 22 := ZMod.card 22
  have cw : (Aᶜ).card = 11 := by rw [Finset.card_compl,gc,ca]
  have count := Split.partition A
  change (Split.paired A).card + (Aᶜ).card = 11 + (Split.paired Aᶜ).card at count
  rw [cw, Nat.add_comm _ 11] at count
  refine ⟨cw,(Nat.add_left_cancel count).symm,?_⟩
  intro b
  have bits := Split.other_bit Aᶜ b
  have holes := Split.Lowering.holes A b
  rw [cw] at bits
  rw [Nat.add_comm] at holes
  exact Nat.add_left_cancel (bits.symm.trans holes.symm)

theorem flipped_defect (q : ℂ) (ca : A.card = 11) (cv : V.card = 11)
    (defect : 2 ≤ dim q A V) : 2 ≤ dim q V A := by
  have one := read_rank q A V
  have two := read_rank q V A
  rw [flip_rank q V A] at two
  rw [cv] at one
  rw [ca] at two
  rw [Nat.add_left_cancel (two.trans one.symm)]
  exact defect

private theorem fewer (hq : IsPrimitiveRoot q 22) (ca : A.card = 11) (cv : V.card = 11)
    (weak : ∀ b, (Split.paired A).card ≤ (Split.layer V b).card)
    (defect : 2 ≤ dim q A V) (b : Bool) :
    2 + (Split.paired Aᶜ).card ≤ (Split.layer V b).card := by
  have count := Split.partition A
  have gc : Fintype.card G = 22 := ZMod.card 22
  rw [Finset.card_compl,gc,ca] at count
  change (Split.vacant A).card + 11 = 11 + (Split.shared A).card at count
  rw [Nat.add_comm _ 11] at count
  have eq := Nat.add_left_cancel count
  have room : (Split.layer V (!b)).card ≤ ((Split.shared A)ᶜ).card := by
    have lo : (Split.vacant A).card ≤ (Split.layer V b).card := weak b
    have card := Split.other_bit V b
    rw [Finset.card_compl,Fintype.card_fin]
    rw [cv] at card
    rw [← eq]
    calc
      _ = 11 - (Split.layer V b).card := by
        exact (Nat.add_sub_cancel_left (Split.layer V b).card (Split.layer V (!b)).card).symm.trans
          (congrArg (fun n : ℕ => n - (Split.layer V b).card) card.symm)
      _ ≤ 11 - (Split.vacant A).card := Nat.sub_le_sub_left lo _
  have cap := Split.select_bound (A := A) (V := V) hq b room (weak b)
  change 2 + (Split.shared A).card ≤ (Split.layer V b).card
  rw [← eq]
  have size : (Split.vacant A).card ≤ (Split.layer V b).card := weak b
  exact (Nat.add_le_add_right (defect.trans cap) _).trans (Nat.sub_add_cancel size).le

theorem fitted_room (hq : IsPrimitiveRoot q 22) (ca : A.card = 11) (cv : V.card = 11)
    (fit : Cyc22.Rect.Grading.fitsBoth (A,V)) (defect : 2 ≤ dim q A V) :
    (∀ b, 2 + (Split.paired Aᶜ).card ≤ (Split.layer V b).card) ∧
    (∀ b, 2 + (Split.paired V).card ≤ (Split.layer Aᶜ b).card) := by
  obtain ⟨capA,capV⟩ := fitted_cross ca cv fit
  have back := flipped_defect q ca cv defect
  refine ⟨fewer hq ca cv capA defect,?_⟩
  intro b
  have bound := fewer hq cv ca capV back (!b)
  rw [(size_eleven cv).2.1] at bound
  have bits := (size_eleven (size_eleven ca).1).2.2 b
  rw [compl_compl] at bits
  exact bound.trans bits.le

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
