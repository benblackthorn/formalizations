module

import Cyc22EraseBlockFlip
import Cyc22LiveMove
public import Cyc22EraseNeighbourLines

public section

/- The central Euler block is F[J,Iᶜ]. Its transpose is plain,
   and the auxiliary roster uses V = −(Jᶜ), not J or Jᶜ. -/
open Cyc22.LengthInterface.Boundary renaming freq_count → reflected_card
open Cyc22.LengthInterface.Boundary renaming freq_mem → in_freqZeros
open Cyc22.LengthInterface.Boundary renaming frequency_reverse → undo

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
open scoped Classical

variable {q : ℂ} {I J : Finset G} {h w : G → ℂ}

theorem nonzero_twice (hq : IsPrimitiveRoot q 22) (x : G → ℂ) (i : G) :
    wave q (wave q x) i ≠ 0 ↔ x (-i) ≠ 0 := by
  rw [RadialBlock.double_at hq]
  exact ⟨fun n z => n (by rw [z,zero_mul]),
    fun n => mul_ne_zero n (show (22 : ℂ) ≠ 0 by norm_num)⟩

theorem nonzero_rev (q : ℂ) (x : G → ℂ) (i : G) :
    reflected q x i ≠ 0 ↔ wave q x (-i) ≠ 0 := by
  rw [reflected,wave_read]
  exact ⟨fun n z => n (by rw [z,zero_div]),
    fun n => div_ne_zero n (show (22 : ℂ) ≠ 0 by norm_num)⟩

theorem to_euler (hq : IsPrimitiveRoot q 22) (line : Lines q I (freqZeros J) h w) :
    Lines q J Iᶜ (reflected q h) (wave q w) := by
  refine ⟨?_,line.2.2.2,?_,?_⟩
  · intro j
    simp only [nonzero_rev,line.2.2.1 (-j),Finset.mem_compl,in_freqZeros,neg_neg,not_not]
  · rw [← wave_read,wave_inverse hq,compl_compl]
    exact line.1
  · intro j
    rw [nonzero_twice hq,line.2.1 (-j),in_freqZeros,neg_neg,Finset.mem_compl]

theorem from_euler (hq : IsPrimitiveRoot q 22) (line : Lines q J Iᶜ h w) :
    Lines q I (freqZeros J) (wave q h) (reflected q w) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [compl_compl] using line.2.2.1
  · intro i
    rw [nonzero_rev,line.2.2.2 (-i),in_freqZeros,Finset.mem_compl]
  · intro i
    simp only [nonzero_twice hq,line.1 (-i),Finset.mem_compl,in_freqZeros,not_not]
  · rw [← wave_read,wave_inverse hq]
    exact line.2.1

/-- Two eleven-site masks with rank ten and prescribed ranks after single moves. -/
@[expose] def Neighbours (q : ℂ) (I J : Finset G) : Prop :=
  I.card = 11 ∧ J.card = 11 ∧
    (subFourier q J Iᶜ).rank = 10 ∧ Moves q J Iᶜ

theorem live_iff (hq : IsPrimitiveRoot q 22) (I J : Finset G) :
    Live q I (freqZeros J) ↔ Neighbours q I J := by
  have gc : Fintype.card G = 22 := ZMod.card 22
  constructor
  · rintro ⟨ci,cv,_,h,w,line⟩
    have cj := reflected_card cv
    rw [undo] at cj
    have cc : (Iᶜ).card = 11 := by rw [Finset.card_compl,gc,ci]
    have e := to_euler (I := I) (J := J) hq line
    exact ⟨ci,cj,Split.exact_ten (A := J) (V := Iᶜ) hq cj cc e.2.1 e.2.2.2,
      moves_of_lines e⟩
  · rintro ⟨ci,cj,rk,m⟩
    have cc : (Iᶜ).card = 11 := by rw [Finset.card_compl,gc,ci]
    have cv := reflected_card cj
    obtain ⟨h,w,line⟩ := lines_of_moves cj cc rk m
    have e := from_euler (I := I) (J := J) hq line
    exact ⟨ci,cv,Split.exact_ten (A := I) (V := freqZeros J) hq ci cv e.2.1 e.2.2.2,
      wave q h,reflected q w,e⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
