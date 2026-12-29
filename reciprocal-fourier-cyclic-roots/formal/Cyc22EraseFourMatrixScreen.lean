module

public import Cyc22EraseFourMatrixKernel
public import Cyc22EraseFourHandoff
public import Cyc22EraseFourMasks

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Direct
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound Recover Short Schur
open Cyc22.Rect.Grading.Over

attribute [local irreducible] rankTen

variable {q : ℂ}

/-- The corrected Schur equation and the contact are recovered from the
same literal pair. The minus case takes the left kernel, at the same q. -/
theorem ordered_screen (hq : IsPrimitiveRoot q 22) (A V : Finset G)
    (sa : A.card = 11) (sv : V.card = 11)
    (ma : minoritySize A = 5) (mv : minoritySize V = 4)
    (da : doubled A = 1) (dv : doubled V = 3)
    (ten : (subFourier q A V).rank = 10) :
    ∃ (r k s : Bool) (w : MapKey),
      Chi.observe r A = move w (row s) ∧ Contact (facing s (Chi.observe k V)) := by
  obtain ⟨r,lr,sr,u⟩ := positions_wide A sa ma da
  obtain ⟨w,M,keys,wide⟩ := Schur.normalize _ lr sr u
  obtain ⟨k,both⟩ := narrow V sv mv dv
  obtain ⟨c,a,b,d,cols⟩ := both true
  obtain ⟨c',v,j,l,rows⟩ := both false
  change Slots (Chi.observe k V) c a b d at cols
  change Slots (Chi.observe k V).swap c' v j l at rows
  have ec := swap_common cols rows
  subst c'
  obtain ⟨f,hf⟩ := original_kernel sv ten
  have n : Null q (put r (move w (shape M))) (put k (Chi.observe k V)) f := by
    rw [← wide, restore, restore]
    exact hf
  have board : Board q w M (Chi.observe k V) c a b d v j l :=
    ⟨keys,cols,rows,(Schur.reduce hq keys n).corrected hq cols rows⟩
  obtain ⟨s,sh⟩ := Jet.exact_board hq board
  rw [sh] at wide n
  refine ⟨r,k,s,w,wide,?_⟩
  cases s
  · have t : (subFourier q V A).rank = 10 := by rw [flip_rank q V A]; exact ten
    obtain ⟨g,hg⟩ := original_kernel sa t
    have m : Null q (put k (Chi.observe k V).swap.swap) (wider r false w) g := by
      change Null q (put k (Chi.observe k V)) (wider r false w) g
      rw [restore,read_wider wide]
      exact hg
    exact Slot.contact (minus_slot (p := (Chi.observe k V).swap) hq m) hq rows
  · change Null q (wider r true w) (put k (Chi.observe k V)) f at n
    exact (plus_slot hq n).contact hq cols

theorem screened (hq : IsPrimitiveRoot q 22) : Necessary q := by
  intro p address mem
  rw [ten_address hq,eleven_iff hq] at mem
  obtain ⟨sa,sv,_,ten⟩ := mem
  unfold assignment at address
  by_cases left : minoritySize p.1 = 4 ∧ minoritySize p.2 = 5
  · rw [ite_eq_left left] at address
    have va : doubled p.1 = 3 := congrArg Prod.fst address
    have vb : doubled p.2 = 1 := congrArg Prod.snd address
    have t : (subFourier q p.2 p.1).rank = 10 := by rw [flip_rank q p.2 p.1]; exact ten
    obtain ⟨r,k,s,w,h,c⟩ := ordered_screen hq p.2 p.1 sv sa left.2 left.1 vb va t
    exact ⟨true,r,k,s,w,h,c⟩
  rw [ite_eq_right left] at address
  by_cases right : minoritySize p.2 = 4 ∧ minoritySize p.1 = 5
  · rw [ite_eq_left right] at address
    have va : doubled p.2 = 3 := congrArg Prod.fst address
    have vb : doubled p.1 = 1 := congrArg Prod.snd address
    obtain ⟨r,k,s,w,h,c⟩ := ordered_screen hq p.1 p.2 sa sv right.2 right.1 vb va ten
    exact ⟨false,r,k,s,w,h,c⟩
  rw [ite_eq_right right] at address
  exact False.elim ((by decide : ((5,5) : ℕ × ℕ) ≠ (3,1)) address)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Direct
end
