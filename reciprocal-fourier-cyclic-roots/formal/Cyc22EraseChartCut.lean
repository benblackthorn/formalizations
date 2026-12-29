module

public import Cyc22EraseSplitExclude
public import Cyc22EraseChartLive

public section

/- First turn the ordered sparse exclusion into the one-sided
   requirement on the actual zero labels. The kernel bound
   has the same ordered A,V as the marked patch. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w : G → ℂ}
variable {c : Choice q k h w}

theorem original_cut (hq : IsPrimitiveRoot q 22) (t : G → ℂ) (nt : t ≠ 0)
    (law : Law (primal q) t) : (timeZeros (primal q t)).card ≤ 11 := by
  have one : ExactSupport t (timeZeros (primal q t))ᶜ := by
    intro i
    rw [Finset.mem_compl]
    exact (not_congr (row_yes q t i)).symm
  have two : ExactSupport (wave q t) (frequencyZeros (primal q t))ᶜ := by
    rw [← wave_read]
    intro j
    rw [Finset.mem_compl,frequencyZeros,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
    rfl
  by_contra large
  have size : ((timeZeros (primal q t))ᶜ).card < 11 := by
    have gc : Fintype.card G = 22 := ZMod.card 22
    rw [Finset.card_compl,gc]
    have big : 12 ≤ (timeZeros (primal q t)).card := Nat.lt_of_not_ge large
    exact lt_of_le_of_lt (Nat.sub_le_sub_left big 22) (by decide : 22-12 < 11)
  exact Split.exclude_sparse (A := frequencyZeros (primal q t)) hq nt law size one two

theorem original_chart (hq : IsPrimitiveRoot q 22)
    (p : special c →ₐ[ℂ] ℂ) (hr : p (specialize (base c) (radial c)) = 0) :
    Live q (rowsOf q (primalAt p)) (cols q (primalAt p)) ∧
    Lines q (rowsOf q (primalAt p)) (cols q (primalAt p))
      (leftAt p) (reflected q (primalAt p)) ∧
    Moves q (rowsOf q (primalAt p)) (cols q (primalAt p)) ∧
    freqZeros (cols q (primalAt p)) = frequencyZeros (primal q (primalAt p)) :=
  chart_live hq p hr (original_cut hq) (Split.bound hq)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
end
