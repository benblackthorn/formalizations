module

public import BHP7JointPlusData

public section

namespace Butson.EightGap.Spin.JointPlus

open JointRows

private theorem m00 : middleBlock 0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m01 : middleBlock 1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m02 : middleBlock 2 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m03 : middleBlock 3 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m04 : middleBlock 4 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m05 : middleBlock 5 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m06 : middleBlock 6 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m07 : middleBlock 7 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m08 : middleBlock 8 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m09 : middleBlock 9 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m10 : middleBlock 10 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m11 : middleBlock 11 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m12 : middleBlock 12 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m13 : middleBlock 13 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m14 : middleBlock 14 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m15 : middleBlock 15 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m16 : middleBlock 16 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m17 : middleBlock 17 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m18 : middleBlock 18 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m19 : middleBlock 19 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m20 : middleBlock 20 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m21 : middleBlock 21 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m22 : middleBlock 22 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem m23 : middleBlock 23 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem middle : ∀ i, RowCheck.Prefix data.middleL data.middleR i 12 := by
  have allRows := cover24 middleBlock
    m00 m01 m02 m03 m04 m05 m06 m07 m08 m09 m10 m11
    m12 m13 m14 m15 m16 m17 m18 m19 m20 m21 m22 m23
  exact fun i => finish12 data.middleL data.middleR i (allRows i)

end Butson.EightGap.Spin.JointPlus
