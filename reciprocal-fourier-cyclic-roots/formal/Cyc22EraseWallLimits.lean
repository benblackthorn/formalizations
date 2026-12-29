module

public import Cyc22EraseSquareColumns
public import Cyc22EraseSquareWall

public section

/- All inequalities below hold on the original ordered rank-ten
   squares. In particular no exact-support vector is an input. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
open scoped Classical

attribute [local irreducible] rankTen
open Cyc22.Rect.Grading.Over
open Cyc22.Rect.Grading.Regular

variable {q : ℂ} {A V : Finset G}

theorem minority_width (V : Finset G) : minoritySize V = Split.width V := by
  unfold minoritySize Split.width Split.smallBit
  by_cases h : (Split.layer V false).card ≤ (Split.layer V true).card
  · rw [ite_eq_left h,min_eq_left h]
  · rw [ite_eq_right h,min_eq_right (lt_of_not_ge h).le]

theorem minority_bounded (ca : A.card = 11) : minoritySize A ≤ 5 := by
  rw [minority_width]
  have h := Split.twice_width A
  omega

theorem minority_complement (ca : A.card = 11) : minoritySize Aᶜ = minoritySize A := by
  have f : (Split.layer Aᶜ true).card = (Split.layer A false).card :=
    (size_eleven ca).2.2 false
  have t : (Split.layer Aᶜ false).card = (Split.layer A true).card :=
    (size_eleven ca).2.2 true
  unfold minoritySize
  rw [f,t,min_comm]

theorem inside_minority (A : Finset G) : (Split.paired A).card ≤ minoritySize A := by
  unfold minoritySize Split.paired
  apply le_min
  · exact Finset.card_le_card (fun _ h => (Finset.mem_inter.mp h).1)
  · exact Finset.card_le_card (fun _ h => (Finset.mem_inter.mp h).2)

theorem strict_bit (hq : IsPrimitiveRoot q 22) (ca : A.card = 11) (cv : V.card = 11)
    (cap : ∀ b, (Split.paired A).card ≤ (Split.layer V b).card)
    (one : dim q A V = 1) (b : Bool) :
    (Split.paired A).card < (Split.layer V b).card := by
  have room : (Split.layer V (!b)).card ≤ ((Split.shared A)ᶜ).card := by
    have card := Split.other_bit V b
    have lo := cap b
    rw [Finset.card_compl,Fintype.card_fin]
    change (Split.layer V (!b)).card ≤ 11 - (Split.paired Aᶜ).card
    rw [(size_eleven ca).2.1]
    rw [cv] at card
    calc
      _ = 11 - (Split.layer V b).card := by
        exact (Nat.add_sub_cancel_left (Split.layer V b).card (Split.layer V (!b)).card).symm.trans
          (congrArg (fun n : ℕ => n - (Split.layer V b).card) card.symm)
      _ ≤ 11 - (Split.paired A).card := Nat.sub_le_sub_left lo _
  have hi := Split.select_bound (A := A) (V := V) hq b room (cap b)
  change dim q A V ≤ (Split.layer V b).card - (Split.paired A).card at hi
  by_contra bad
  rw [one,Nat.sub_eq_zero_of_le (le_of_not_gt bad)] at hi
  exact (by decide : ¬ (1:ℕ) ≤ 0) hi

private theorem at_least_two (hq : IsPrimitiveRoot q 22) (ca : A.card = 11)
    (cv : V.card = 11) (one : dim q A V = 1)
    (lo : ∀ b, (Split.paired A).card < (Split.layer V b).card)
    (back : ∀ b, (Split.paired V).card < (Split.layer A b).card) :
    2 ≤ minoritySize V := by
  rw [minority_width]
  let b := Split.smallBit V
  change 2 ≤ (Split.layer V b).card
  have pos := lo b
  by_contra bad
  have empty : (Split.paired Aᶜ).card = 0 := by
    rw [(size_eleven ca).2.1]
    have bit : (Split.layer V b).card ≤ 1 := Nat.le_of_lt_succ (lt_of_not_ge bad)
    exact le_antisymm (Nat.le_of_lt_succ (lt_of_lt_of_le pos bit)) (Nat.zero_le _)
  have mix (d : Bool) : 0 < (Split.layer Aᶜ d).card := by
    have rev := (size_eleven (size_eleven ca).1).2.2 d
    rw [compl_compl] at rev
    have h := back (!d)
    rw [← rev]
    exact lt_of_le_of_lt (Nat.zero_le _) h
  obtain ⟨i,hi⟩ := Finset.card_pos.mp
    (show 0 < (Split.layer V b).card from lt_of_le_of_lt (Nat.zero_le _) pos)
  have test := Split.Disjoint.delete_one hq A V empty (size_eleven ca).1 cv mix b i hi
  rw [one] at test
  exact bad test

theorem limits (hq : IsPrimitiveRoot q 22) (hit : (A,V) ∈ rankTen q) :
    2 ≤ minoritySize A ∧ 2 ≤ minoritySize V ∧ minoritySize A ≠ minoritySize V ∧
    (Split.paired A).card < minoritySize V ∧ (Split.paired V).card < minoritySize A ∧
    minoritySize A ≤ 5 ∧ minoritySize V ≤ 5 := by
  rw [ten_address hq,eleven_iff hq] at hit
  obtain ⟨ca,cv,fit,rk⟩ := hit
  have rr := read_rank q A V
  have tt := read_rank q V A
  rw [flip_rank q V A] at tt
  rw [rk,cv] at rr
  have one : dim q A V = 1 :=
    Nat.add_left_cancel (show 10 + dim q A V = 10 + 1 from rr)
  rw [rk,ca] at tt
  have two : dim q V A = 1 :=
    Nat.add_left_cancel (show 10 + dim q V A = 10 + 1 from tt)
  obtain ⟨cap,rev⟩ := fitted_cross ca cv fit
  have lo := strict_bit hq ca cv cap one
  have back := strict_bit hq cv ca rev two
  refine ⟨at_least_two hq cv ca two back lo,at_least_two hq ca cv one lo back,
    ?_,?_,?_,minority_bounded ca,minority_bounded cv⟩
  · have dif := Split.difference hq A V (cv.trans (size_eleven ca).1.symm) cv.le
    rw [← minority_width,← minority_width,minority_complement ca] at dif
    intro same
    simp only [one,same,Nat.sub_self,max_self,Nat.zero_sub] at dif
    exact (by decide : ¬ (1:ℕ) ≤ 0) dif
  · rw [minority_width]
    exact lo (Split.smallBit V)
  · rw [minority_width]
    exact back (Split.smallBit A)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
