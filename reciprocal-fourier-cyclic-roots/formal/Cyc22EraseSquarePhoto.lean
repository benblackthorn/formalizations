module

public import Cyc22EraseNeighbourMasks
public import Cyc22SquareLast

public section

open scoped BigOperators

/- The literal sums are positive q^(ij), with an ordinary transpose.
   The auxiliary column mask is −Jᶜ, not J or Iᶜ. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
open scoped Classical
open Split

variable {q : ℂ} {A V I J : Finset G}

private theorem right_sum (q : ℂ) (x : G → ℂ) (i : G) :
    wave q x i = ∑ j : G, x j * q^(i.val*j.val) := by
  rw [← wave_read]
  unfold fwd
  apply Finset.sum_congr rfl
  intro j _
  rw [phase,coeff,mul_comm]
  rfl

private theorem left_sum (q : ℂ) (x : G → ℂ) (j : G) :
    wave q x j = ∑ i : G, x i * q^(i.val*j.val) := by
  rw [right_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.mul_comm j.val i.val]

theorem support_read (q : ℂ) (A V : Finset G) :
    Cyc22.Rect.Grading.Regular.fullSupport q (A,V) ↔
      ∃ h w : G → ℂ, Lines q A V h w := by
  constructor
  · rintro ⟨h,w,ah,vw,lh,rw'⟩
    refine ⟨h,w,ah,vw,?_,?_⟩
    · intro j
      rw [left_sum,Finset.mem_compl]
      exact lh j
    · intro i
      rw [right_sum,Finset.mem_compl]
      exact rw' i
  · rintro ⟨h,w,ah,vw,lh,rw'⟩
    refine ⟨h,w,ah,vw,?_,?_⟩
    · intro j
      simpa only [left_sum,Finset.mem_compl] using lh j
    · intro i
      simpa only [right_sum,Finset.mem_compl] using rw' i

theorem live_as_square (hq : IsPrimitiveRoot q 22) (I J : Finset G) :
    Live q I (freqZeros J) ↔
      I.card = 11 ∧ J.card = 11 ∧ Cyc22.Rect.Grading.Regular.fullSupport q (J,Iᶜ) := by
  rw [live_iff hq,support_read]
  have gc : Fintype.card G = 22 := ZMod.card 22
  have size (ci : I.card = 11) : (Iᶜ).card = 11 := by
    rw [Finset.card_compl,gc,ci]
  constructor
  · rintro ⟨ci,cj,rk,m⟩
    exact ⟨ci,cj,lines_of_moves cj (size ci) rk m⟩
  · rintro ⟨ci,cj,h,w,line⟩
    exact ⟨ci,cj,exact_ten (A := J) (V := Iᶜ) hq cj (size ci) line.2.1 line.2.2.2,
      moves_of_lines line⟩

theorem strict_cross (hq : IsPrimitiveRoot q 22) (ca : A.card = 11) (cv : V.card = 11)
    (full : Cyc22.Rect.Grading.Regular.fullSupport q (A,V)) (b : Bool) :
    (Split.paired A).card < (layer V b).card ∧ (Split.paired V).card < (layer A b).card := by
  obtain ⟨h,w,one,two,fh,fw⟩ := (support_read q A V).mp full
  exact ⟨vacancies_lt (A := A) hq two fw b ((mixed_eleven hq ca cv two fw).1 b),
    vacancies_lt (A := V) hq one fh b ((mixed_eleven hq cv ca one fh).1 b)⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
