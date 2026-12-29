module

public import Mathlib.NumberTheory.Primorial
import RFT31FurtherOffsets
public import RFT31RangeStatement
public import RFT31OrientStatement
import RFT31Range
import RFT31RosterWitnessRows
import RFT31NamedRelation

public section
open Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Further
  renaming root26 → frequency

noncomputable section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MateRange

open CongruenceTorus CongruenceTorus.Indexed
open NinthRoster NinthRoster.NamedNine NinthRoster.NinthFibre NinthRoster.CyclicFibre
open Roster.Fifth.Displayed.Numbered.Examples
open ThreePower.Circle.ShortWindow (point)

/-- The dephased two-letter row has its own mate on the same alphabet. -/
@[expose] def shortRow (i : ZMod 2) : ℂ := if i = 0 then 1 else point 3

private theorem cubes : ∀ i, shortRow i ^ 3 = 1 := by
  intro i
  unfold shortRow
  split
  · exact one_pow _
  · exact cubic.1

private theorem autocorrelation : mating shortRow shortRow := by
  intro h hh
  have hs : h = 1 := (show ∀ j : ZMod 2, j ≠ 0 → j = 1 by decide) h hh
  have hc : point 3 ^ 2 + point 3 + 1 = 0 := by
    apply (mul_eq_zero.mp (show (point 3 - 1) * (point 3 ^ 2 + point 3 + 1) = 0 by
      linear_combination cubic.1)).resolve_left
    exact sub_ne_zero.mpr cubic.2
  have hinv : (point 3)⁻¹ = point 3 ^ 2 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination cubic.1
  rw [hs]
  have he : (1 : ZMod 2) + 1 = 0 := by decide
  have val : lag shortRow 1 = -1 := by
    have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    unfold lag
    rw [hu, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    change shortRow (0 + 1) / shortRow 0 + shortRow (1 + 1) / shortRow 1 = -1
    simp only [zero_add, he, shortRow, one_ne_zero, ↓reduceIte, div_one, one_div, hinv]
    linear_combination hc
  rw [val]
  norm_num

/-- Both the hypotheses on a length-two pair and the uniform exponent hold at that pair. -/
theorem short_exponent :
    ∃ r : ℕ, 0 < r ∧ r ≤ 2 ^ (2 - 1) ∧ ∀ j : ZMod 2, shortRow j ^ (primorial (2 * 2) * r) = 1 :=
  full_range.2.1 2 (by decide) (by decide) shortRow shortRow cubes cubes autocorrelation
    shortRow ⟨by simp [shortRow], fun j =>
      isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by decide, cubes j⟩, autocorrelation⟩

/-- Index nine has the full conclusion on both shores. -/
theorem ninth_key :
    fixedRow (key 9) false (point 9) (point 26) ∧
      fixedRow (key 9) true (point 9) (point 26) := by
  have h := (fixed_row_range.2.2.2.2.2.1 9 (key 9) (readerRefl _)).2 _ (readerRefl _)
  exact ⟨h false _ _ ninth frequency, h true _ _ ninth frequency⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MateRange
end
