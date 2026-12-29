module

public import Cyc22EraseSegrePencilRows

public section

/- Weighted pencil: no normalization by the section until its unit is proved. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q a : ℂ} {s : R} {X Y T : G → R}

/-- Segre family with unit radial coordinate from the twisted pencil rows. -/
@[expose] def PencilRows.family (r : PencilRows q s X Y T) : SegreFamily q R where
  s := s
  g := 1
  F i j := X i * twist s Y j
  H i j := -(X i * T j)
  μ := pivotZero.μ
  ν := pivotZero.ν
  balanced := pivotZero.balanced
  time i := by rw [r.twisted,one_mul]
  freq j := by
    have zero : pivotZero.ν j = 0 := rfl
    calc
      _ = -(fwd q X j * T j) := by
        rw [fwd,fwd,Finset.sum_mul,← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [r.freq,zero,map_zero,mul_zero,add_zero,one_mul]
  annihilate i l := by
    calc
      _ = X i * (twist s Y l - dual q T l) := by
        rw [mul_sub,dual,dual,Finset.mul_sum,sub_eq_add_neg,← Finset.sum_neg_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [r.every,sub_self,mul_zero]
  minor L I i j := by ring
  mixed L I i j := by ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
end
