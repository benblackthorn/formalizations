module

import BHP7JointRows

public import BHP7SinglePlus

import BHP7PivotValidateSinglePlus

public section

/-! Each row checks its chunks together to share the reduction of the
sparse data. The same labelled decoder supplies all three families. -/
noncomputable section
namespace Butson.EightGap.Spin.Digits.Six.SinglePlus

/-- Ordering of the 21 pivot and fifteen free angular coordinates. -/
private abbrev colCut : (Fin 21 ⊕ Fin 15) ≃ Cell :=
  PivotIndex.e PivotIndex.singlePlus_valid

/-- Row selection for the order-21 angular pivot block. -/
private abbrev rowPick : Fin 21 → Cell :=
  PivotIndex.single PivotIndex.singlePlus_valid

/-- Inverse numerator of the order-21 angular pivot block. -/
private abbrev pivotData : Matrix (Fin 21) (Fin 21) Octic :=
  PivotIndex.singleN PivotIndex.singlePlus_data

/-- Numerators expressing the fifteen free angular columns through the pivots. -/
private abbrev freeData : Matrix (Fin 21) (Fin 15) Octic :=
  PivotIndex.singleT PivotIndex.singlePlus_data

open Butson.EightGap.Spin.JointRows (peel)

private theorem all21 {P : Fin 21 → Prop}
    (h00 : P 0) (h01 : P 1) (h02 : P 2) (h03 : P 3)
    (h04 : P 4) (h05 : P 5) (h06 : P 6) (h07 : P 7)
    (h08 : P 8) (h09 : P 9) (h10 : P 10) (h11 : P 11)
    (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15)
    (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19)
    (h20 : P 20) :
    ∀ i, P i := by
  refine peel (n := 20) h00 ?_
  refine peel (n := 19) h01 ?_
  refine peel (n := 18) h02 ?_
  refine peel (n := 17) h03 ?_
  refine peel (n := 16) h04 ?_
  refine peel (n := 15) h05 ?_
  refine peel (n := 14) h06 ?_
  refine peel (n := 13) h07 ?_
  refine peel (n := 12) h08 ?_
  refine peel (n := 11) h09 ?_
  refine peel (n := 10) h10 ?_
  refine peel (n := 9) h11 ?_
  refine peel (n := 8) h12 ?_
  refine peel (n := 7) h13 ?_
  refine peel (n := 6) h14 ?_
  refine peel (n := 5) h15 ?_
  refine peel (n := 4) h16 ?_
  refine peel (n := 3) h17 ?_
  refine peel (n := 2) h18 ?_
  refine peel (n := 1) h19 ?_
  refine peel (n := 0) h20 ?_
  exact fun i => Fin.elim0 i

open Butson.EightGap.Spin.JointRows renaming cover6 → all6

private theorem p00 : pivotRow colCut rowPick pivotData 0 :=
  by decide +kernel
private theorem p01 : pivotRow colCut rowPick pivotData 1 :=
  by decide +kernel
private theorem p02 : pivotRow colCut rowPick pivotData 2 :=
  by decide +kernel
private theorem p03 : pivotRow colCut rowPick pivotData 3 :=
  by decide +kernel
private theorem p04 : pivotRow colCut rowPick pivotData 4 :=
  by decide +kernel
private theorem p05 : pivotRow colCut rowPick pivotData 5 :=
  by decide +kernel
private theorem p06 : pivotRow colCut rowPick pivotData 6 :=
  by decide +kernel
private theorem p07 : pivotRow colCut rowPick pivotData 7 :=
  by decide +kernel
private theorem p08 : pivotRow colCut rowPick pivotData 8 :=
  by decide +kernel
private theorem p09 : pivotRow colCut rowPick pivotData 9 :=
  by decide +kernel
private theorem p10 : pivotRow colCut rowPick pivotData 10 :=
  by decide +kernel
private theorem p11 : pivotRow colCut rowPick pivotData 11 :=
  by decide +kernel
private theorem p12 : pivotRow colCut rowPick pivotData 12 :=
  by decide +kernel
private theorem p13 : pivotRow colCut rowPick pivotData 13 :=
  by decide +kernel
private theorem p14 : pivotRow colCut rowPick pivotData 14 :=
  by decide +kernel
private theorem p15 : pivotRow colCut rowPick pivotData 15 :=
  by decide +kernel
private theorem p16 : pivotRow colCut rowPick pivotData 16 :=
  by decide +kernel
private theorem p17 : pivotRow colCut rowPick pivotData 17 :=
  by decide +kernel
private theorem p18 : pivotRow colCut rowPick pivotData 18 :=
  by decide +kernel
private theorem p19 : pivotRow colCut rowPick pivotData 19 :=
  by decide +kernel
private theorem p20 : pivotRow colCut rowPick pivotData 20 :=
  by decide +kernel

private theorem m00 : middleRow colCut rowPick pivotData freeData 0 :=
  by decide +kernel
private theorem m01 : middleRow colCut rowPick pivotData freeData 1 :=
  by decide +kernel
private theorem m02 : middleRow colCut rowPick pivotData freeData 2 :=
  by decide +kernel
private theorem m03 : middleRow colCut rowPick pivotData freeData 3 :=
  by decide +kernel
private theorem m04 : middleRow colCut rowPick pivotData freeData 4 :=
  by decide +kernel
private theorem m05 : middleRow colCut rowPick pivotData freeData 5 :=
  by decide +kernel
private theorem m06 : middleRow colCut rowPick pivotData freeData 6 :=
  by decide +kernel
private theorem m07 : middleRow colCut rowPick pivotData freeData 7 :=
  by decide +kernel
private theorem m08 : middleRow colCut rowPick pivotData freeData 8 :=
  by decide +kernel
private theorem m09 : middleRow colCut rowPick pivotData freeData 9 :=
  by decide +kernel
private theorem m10 : middleRow colCut rowPick pivotData freeData 10 :=
  by decide +kernel
private theorem m11 : middleRow colCut rowPick pivotData freeData 11 :=
  by decide +kernel
private theorem m12 : middleRow colCut rowPick pivotData freeData 12 :=
  by decide +kernel
private theorem m13 : middleRow colCut rowPick pivotData freeData 13 :=
  by decide +kernel
private theorem m14 : middleRow colCut rowPick pivotData freeData 14 :=
  by decide +kernel
private theorem m15 : middleRow colCut rowPick pivotData freeData 15 :=
  by decide +kernel
private theorem m16 : middleRow colCut rowPick pivotData freeData 16 :=
  by decide +kernel
private theorem m17 : middleRow colCut rowPick pivotData freeData 17 :=
  by decide +kernel
private theorem m18 : middleRow colCut rowPick pivotData freeData 18 :=
  by decide +kernel
private theorem m19 : middleRow colCut rowPick pivotData freeData 19 :=
  by decide +kernel
private theorem m20 : middleRow colCut rowPick pivotData freeData 20 :=
  by decide +kernel

private theorem s00 : schurRow colCut freeData (0, 0) :=
  by decide +kernel
private theorem s01 : schurRow colCut freeData (0, 1) :=
  by decide +kernel
private theorem s02 : schurRow colCut freeData (0, 2) :=
  by decide +kernel
private theorem s03 : schurRow colCut freeData (0, 3) :=
  by decide +kernel
private theorem s04 : schurRow colCut freeData (0, 4) :=
  by decide +kernel
private theorem s05 : schurRow colCut freeData (0, 5) :=
  by decide +kernel
private theorem s10 : schurRow colCut freeData (1, 0) :=
  by decide +kernel
private theorem s11 : schurRow colCut freeData (1, 1) :=
  by decide +kernel
private theorem s12 : schurRow colCut freeData (1, 2) :=
  by decide +kernel
private theorem s13 : schurRow colCut freeData (1, 3) :=
  by decide +kernel
private theorem s14 : schurRow colCut freeData (1, 4) :=
  by decide +kernel
private theorem s15 : schurRow colCut freeData (1, 5) :=
  by decide +kernel
private theorem s20 : schurRow colCut freeData (2, 0) :=
  by decide +kernel
private theorem s21 : schurRow colCut freeData (2, 1) :=
  by decide +kernel
private theorem s22 : schurRow colCut freeData (2, 2) :=
  by decide +kernel
private theorem s23 : schurRow colCut freeData (2, 3) :=
  by decide +kernel
private theorem s24 : schurRow colCut freeData (2, 4) :=
  by decide +kernel
private theorem s25 : schurRow colCut freeData (2, 5) :=
  by decide +kernel
private theorem s30 : schurRow colCut freeData (3, 0) :=
  by decide +kernel
private theorem s31 : schurRow colCut freeData (3, 1) :=
  by decide +kernel
private theorem s32 : schurRow colCut freeData (3, 2) :=
  by decide +kernel
private theorem s33 : schurRow colCut freeData (3, 3) :=
  by decide +kernel
private theorem s34 : schurRow colCut freeData (3, 4) :=
  by decide +kernel
private theorem s35 : schurRow colCut freeData (3, 5) :=
  by decide +kernel
private theorem s40 : schurRow colCut freeData (4, 0) :=
  by decide +kernel
private theorem s41 : schurRow colCut freeData (4, 1) :=
  by decide +kernel
private theorem s42 : schurRow colCut freeData (4, 2) :=
  by decide +kernel
private theorem s43 : schurRow colCut freeData (4, 3) :=
  by decide +kernel
private theorem s44 : schurRow colCut freeData (4, 4) :=
  by decide +kernel
private theorem s45 : schurRow colCut freeData (4, 5) :=
  by decide +kernel
private theorem s50 : schurRow colCut freeData (5, 0) :=
  by decide +kernel
private theorem s51 : schurRow colCut freeData (5, 1) :=
  by decide +kernel
private theorem s52 : schurRow colCut freeData (5, 2) :=
  by decide +kernel
private theorem s53 : schurRow colCut freeData (5, 3) :=
  by decide +kernel
private theorem s54 : schurRow colCut freeData (5, 4) :=
  by decide +kernel
private theorem s55 : schurRow colCut freeData (5, 5) :=
  by decide +kernel

private theorem matched :
    SixPivotData.singlePlus.denominator = 24 ∧
    (∀ i, pivotRow colCut rowPick pivotData i) ∧
    (∀ i, middleRow colCut rowPick pivotData freeData i) ∧
    (∀ x, schurRow colCut freeData x) := by
  refine ⟨PivotIndex.singlePlus_denominator, ?_, ?_, ?_⟩
  · exact all21 (P := pivotRow colCut rowPick pivotData)
      p00 p01 p02 p03 p04 p05 p06
      p07 p08 p09 p10 p11 p12 p13
      p14 p15 p16 p17 p18 p19 p20
  · exact all21 (P := middleRow colCut rowPick pivotData freeData)
      m00 m01 m02 m03 m04 m05 m06
      m07 m08 m09 m10 m11 m12 m13
      m14 m15 m16 m17 m18 m19 m20
  · rintro ⟨i, j⟩
    exact all6 (P := fun a => ∀ b : Fin 6, schurRow colCut freeData (a, b))
      (all6 (P := fun b => schurRow colCut freeData (0, b)) s00 s01 s02 s03 s04 s05)
      (all6 (P := fun b => schurRow colCut freeData (1, b)) s10 s11 s12 s13 s14 s15)
      (all6 (P := fun b => schurRow colCut freeData (2, b)) s20 s21 s22 s23 s24 s25)
      (all6 (P := fun b => schurRow colCut freeData (3, b)) s30 s31 s32 s33 s34 s35)
      (all6 (P := fun b => schurRow colCut freeData (4, b)) s40 s41 s42 s43 s44 s45)
      (all6 (P := fun b => schurRow colCut freeData (5, b)) s50 s51 s52 s53 s54 s55)
      i j

/-- Exact angular pivot identities with rank 21, nullity fifteen and scale 24. -/
def actual : SingleTicket true 21 15 24 :=
  ticket colCut rowPick pivotData freeData matched.2.1 matched.2.2.1 matched.2.2.2

end Butson.EightGap.Spin.Digits.Six.SinglePlus
end
