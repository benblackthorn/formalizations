module

import Cyc22LiveMove
public import Cyc22EraseFlagsCut

public section

/- Address convention: rows are time zeros. The surviving columns
   are the negated complement of the ACTUAL frequency zeros.
   The off-support input to a coloop test is unconstrained. -/
open Cyc22.LengthInterface.Boundary renaming freq_mem → in_freqZeros

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

/-- Reflected complement of the observed frequency zero set. -/
abbrev cols (q : ℂ) (x : G → ℂ) := freqZeros (frequencyZeros (primal q x))

theorem row_yes (q : ℂ) (x : G → ℂ) (i : G) :
    i ∈ timeZeros (primal q x) ↔ x i = 0 := by
  rw [timeZeros, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  rfl

theorem col_yes (q : ℂ) (x : G → ℂ) (i : G) :
    i ∈ cols q x ↔ fwd q x (-i) ≠ 0 := by
  rw [cols,in_freqZeros]
  rw [frequencyZeros, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  rfl

theorem col_no (q : ℂ) (x : G → ℂ) (i : G) :
    i ∉ cols q x ↔ fwd q x (-i) = 0 := by
  simp only [col_yes,not_not]

theorem frequency_back (q : ℂ) (x : G → ℂ) :
    freqZeros (cols q x) = frequencyZeros (primal q x) := by
  apply Finset.ext
  intro j
  rw [in_freqZeros,col_no,neg_neg]
  rw [frequencyZeros, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  rfl

theorem twice (hq : IsPrimitiveRoot q 22) (z : G → ℂ) (j : G) :
    fwd q (fwd q z) j = 0 ↔ z (-j) = 0 := by
  have e := congrFun (wave_reverse hq z) (-j)
  rw [reflected,neg_neg] at e
  have nz : (22 : ℂ) ≠ 0 := by norm_num
  have eqn : fwd q (fwd q z) j = z (-j) * 22 := by
    rw [← e,div_mul_cancel₀ _ nz]
  rw [eqn]
  simp [nz]

theorem full (q : ℂ) (x : G → ℂ) (i : G) :
    i ∈ cols q x ↔ reflected q x i ≠ 0 := by
  have nz : (22 : ℂ) ≠ 0 := by norm_num
  rw [col_yes,reflected]
  exact ⟨fun h => div_ne_zero h nz,fun h eqn => h (by rw [eqn,zero_div])⟩

theorem witness (hq : IsPrimitiveRoot q 22) (x : G → ℂ) :
    reflected q x ∈ K q (timeZeros (primal q x)) (cols q x) := by
  constructor
  · intro i hi
    rw [reflected,(col_no q x i).mp hi,zero_div]
  · intro j hj
    rw [wave_inverse hq]
    exact (row_yes q x j).mp hj

theorem no_time (hq : IsPrimitiveRoot q 22) (law : Law (primal q) x)
    (i : G) (hi : i ∈ timeZeros (primal q x))
    (z : G → ℂ) (hz : z ∈ K q ((timeZeros (primal q x)).erase i) (cols q x)) :
    fwd q z i = 0 := by
  apply law.2 (.inl i) ((row_yes q x i).mp hi) (fwd q z)
  intro f zero ne
  rcases f with t | j
  · have diff : t ≠ i := fun eqn => ne (congrArg Sum.inl eqn)
    exact hz.2 t (Finset.mem_erase.mpr ⟨diff,(row_yes q x t).mpr zero⟩)
  · apply (twice hq z j).mpr
    apply hz.1
    rw [col_no,neg_neg]
    exact zero

theorem no_frequency (hq : IsPrimitiveRoot q 22) (law : Law (primal q) x)
    (i : G) (hi : i ∉ cols q x)
    (z : G → ℂ) (hz : z ∈ K q (timeZeros (primal q x)) (insert i (cols q x))) :
    z i = 0 := by
  have isolated : fwd q (fwd q z) (-i) = 0 := by
    apply law.2 (.inr (-i)) ((col_no q x i).mp hi) (fwd q z)
    intro f zero ne
    rcases f with t | j
    · exact hz.2 t ((row_yes q x t).mpr zero)
    · apply (twice hq z j).mpr
      apply hz.1
      intro mem
      rcases Finset.mem_insert.mp mem with same | old
      · have e := congrArg Neg.neg same
        rw [neg_neg] at e
        exact ne (congrArg Sum.inr e)
      · have bad := (col_yes q x (-j)).mp old
        rw [neg_neg] at bad
        exact bad zero
  have out := (twice hq z (-i)).mp isolated
  rw [neg_neg] at out
  exact out

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
end
