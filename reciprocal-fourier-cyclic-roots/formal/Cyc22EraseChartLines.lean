module

import Cyc22LiveMove
public import Cyc22EraseFlagsMoves
public import Cyc22EraseSupportHalf

public section

/- Recover the original Lines from the two actual chart vectors,
   not from a selected representative or a supplied dependence. -/
open Cyc22.LengthInterface.Boundary renaming freq_mem → in_freqZeros

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w : G → ℂ}
variable {c : Choice q k h w}

/-- Time zero set of the combined primal evaluations. -/
abbrev rowsOf (q : ℂ) (x : G → ℂ) := timeZeros (primal q x)
/-- Observed value of a time dependence coordinate. -/
abbrev leftAt (p : special c →ₐ[ℂ] ℂ) (i : G) := observe p (rd (ident c) i)

theorem read_left (p : special c →ₐ[ℂ] ℂ) (i : G) :
    leftAt p i = opposite q (dualAt p) (.inl i) := by
  unfold leftAt
  rw [d_eq,opposite_map]

theorem read_left_wave (hq : IsPrimitiveRoot q 22)
    (p : special c →ₐ[ℂ] ℂ) (j : G) :
    wave q (leftAt p) j = 0 ↔ dualAt p (-j) = 0 := by
  have change_sign : leftAt p = -(fwd q (dualAt p)) := by
    funext i
    rw [read_left,opposite,transposed]; rfl
  rw [← wave_read,change_sign]
  change readWave q j (-(fwd q (dualAt p))) = 0 ↔ _
  rw [map_neg,neg_eq_zero]
  exact twice hq (dualAt p) j

theorem right_pair (hq : IsPrimitiveRoot q 22) (x : G → ℂ) :
    ExactSupport (reflected q x) (cols q x) ∧
      ExactSupport (wave q (reflected q x)) (rowsOf q x)ᶜ := by
  refine ⟨fun i => (full q x i).symm,?_⟩
  intro i
  rw [← wave_read,wave_inverse hq,Finset.mem_compl]
  exact (not_congr (row_yes q x i)).symm

theorem left_pair (hq : IsPrimitiveRoot q 22) (p : special c →ₐ[ℂ] ℂ)
    (ht : timeZeros (opposite q (dualAt p)) = (rowsOf q (primalAt p))ᶜ)
    (hf : frequencyZeros (opposite q (dualAt p)) =
      (frequencyZeros (primal q (primalAt p)))ᶜ) :
    ExactSupport (leftAt p) (rowsOf q (primalAt p)) ∧
      ExactSupport (wave q (leftAt p)) (cols q (primalAt p))ᶜ := by
  constructor
  · intro i
    have zero : leftAt p i = 0 ↔ i ∉ rowsOf q (primalAt p) := by
      calc
        _ ↔ i ∈ timeZeros (opposite q (dualAt p)) := by
          rw [read_left]
          simp [timeZeros]
        _ ↔ _ := by rw [ht,Finset.mem_compl]
    exact (not_congr zero).trans not_not
  · intro j
    have zero : wave q (leftAt p) j = 0 ↔ j ∈ cols q (primalAt p) := by
      calc
        _ ↔ dualAt p (-j) = 0 := read_left_wave hq p j
        _ ↔ -j ∈ frequencyZeros (opposite q (dualAt p)) := by
          rw [frequencyZeros, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
          rfl
        _ ↔ _ := by rw [hf,Finset.mem_compl,cols,in_freqZeros]
    rw [Finset.mem_compl]
    exact not_congr zero

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
end
