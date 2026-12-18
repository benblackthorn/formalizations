module

public import ConductorDescent.Support.Nineteen.TraceCapacity
import ConductorDescent.Boundary.Conjugation
import ConductorDescent.Support.Nineteen.Collapsed
import ConductorDescent.Support.Nineteen.SevenPhases
import ConductorDescent.Support.Nineteen.MixedBlocks
import ConductorDescent.Support.Nineteen.SignTypes
import ConductorDescent.Support.Nineteen.EraseCycles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The phase and second-cycle counts against four pentagons
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary

namespace Order19

open Interval.Nineteen (Pair)

variable {k q s : ℕ} [NeZero k] {A B : Row} {R : Lags} {η : ℂ}

theorem mixed_trace (pair : Pair k A B) (mixed : Mixed k q s A)
    (lags : InverseLags k A B R) (h : Collapsed k s A η)
    (e : phaseTotal k s R id = s + rowSum A * (η + star η)) :
    let T := (phaseTotal k s R (normalizedTrace k)).re
    (q = 7 → s = 13 → 2 * T ≤ 27) ∧ (q = 5 → T ≤ 15) ∧ (s = 11 → T ≤ 13) := by
  intro T
  have ep := (lags.traced s).same
    ((Traced.nat s).add ((Traced.pair h.1).mul_sign (mixed.signed pair))) e
  have low := trace_interval pair.least h.1
  have high := trace_interval pair.least (star_letter h.1)
  norm_num at low high
  obtain ⟨shape,_⟩ := mixed.data pair
  unfold T
  rw [ep]
  rcases shape with ⟨rfl,rfl,eq⟩ | ⟨rfl,rfl,eq⟩ | ⟨rfl,rfl,eq⟩ <;>
    norm_num [eq,Complex.add_re] <;> linarith only [low.1,low.2,high.1,high.2]

end Order19

/-- Against J the projected sum, trace and second-cycle estimates give
the three upper bounds for X, Y and Z, respectively. -/
theorem one_mixed_capacity_at_nineteen :
  ∀ (k : ℕ) [NeZero k], Odd k → 5 = k.minFac →
    ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    ∀ q s, Mixed k q s A → J B → ∀ R, InverseLags k A B R →
    let T := (phaseTotal k s R (normalizedTrace k)).re
    let L := totalLengthCount s R
    let D := repeatedLags s R
    let N := totalNonbase R
    rowSum (deletePrimary k s ∘ B) = rowSum B ∧
    (∃ η, Collapsed k s A η ∧ phaseTotal k s R id = s + rowSum A * (η + star η)) ∧
    (q = 7 → s = 13 → 2 * T ≤ 27 ∧ 18 + 18 ≤ L ∧ 18 ≤ D ∧ N ≤ 36) ∧
    (q = 5 → T ≤ 15 ∧ 18 + 12 ≤ L ∧ 12 ≤ D ∧ N ≤ 48 ∧
      (∑ t, (R t).length) ≤ 48 + 36) ∧
    (s = 11 → T ≤ 13 ∧ 18 + 20 ≤ L ∧ 10 ≤ D ∧ N ≤ 52) := by
  intro k _ ho least A B h q s mixed j R lags T L D N
  have pair : Interval.Nineteen.Pair k A B := ⟨ho,least,size_time,h⟩
  obtain ⟨P⟩ := mixed.divide pair
  obtain ⟨_,_,_,ds,_⟩ := P.form.form
  have diff : 5 ≠ s := by have := mixed.lengths; omega
  have neg := (j.deleted ho.pos (Pair_five pair) P.form.right diff).sum
  obtain ⟨_,η,c⟩ := mixed.data pair
  have e := one_phase pair lags P.form.right ds (mixed.signed pair) c neg
  obtain ⟨x,y,z⟩ := mixed_trace pair mixed lags c e
  have low : 90 ≤ (L : ℝ) + 4 * T := trace_capacity pair mixed lags
  have base : N + 36 ≤ ∑ t, (R t).length := lower_sum pair lags
  have caps : (∑ t, (R t).length) + 2 * D ≤ 108 ∧
      (s = 13 → L ≤ 18 + D) ∧ L ≤ 18 + 2 * D := lags.totals pair mixed
  refine ⟨neg.trans j.sum.symm,⟨η,c,e⟩,?_,?_,?_⟩
  · intro seven thirteen
    have xt : 2 * T ≤ 27 := x seven thirteen
    have count : 36 ≤ (L : ℝ) := by linarith
    have n : 36 ≤ L := by exact_mod_cast count
    refine ⟨xt,?_⟩
    omega
  · intro five
    have thirteen : s = 13 := by have := (mixed.data pair).1; omega
    have yt : T ≤ 15 := y five
    have count : 30 ≤ (L : ℝ) := by linarith
    have n : 30 ≤ L := by exact_mod_cast count
    refine ⟨yt,?_⟩
    omega
  intro eleven
  have zt : T ≤ 13 := z eleven
  have count : 38 ≤ (L : ℝ) := by linarith
  have n : 38 ≤ L := by exact_mod_cast count
  refine ⟨zt,?_⟩
  omega

theorem one_mixed_capacity_at_nineteen_statement : OneMixedCapacityAtNineteen :=
  one_mixed_capacity_at_nineteen

end ConductorDescent.Statements
