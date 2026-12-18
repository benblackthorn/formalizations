module

public import ConductorDescent.Support.Nineteen.Collapsed
import ConductorDescent.Support.Nineteen.LagBudgets
import Mathlib.Tactic.NormNum

/-!
# The four capacities when the long prime is common
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary

namespace Order19

open Interval.Nineteen (Pair)
open Finset

variable {k q s r u : ℕ} {A B : Row} {R : Lags} {η θ : ℂ}

private theorem length_two :
    ∀ M ∈ fortyParts, 1 ≤ M.count 11 → 1 ≤ M.count 13 → M.length ≤ 4 := by
  decide +kernel

theorem distinct_forced (pair : Pair k A B) (lags : InverseLags k A B R)
    (a : Mixed k q s A) (b : Mixed k r u B) (diff : s ≠ u) :
    (∀ t : Time, t ≠ 1 → 1 ≤ number 11 (R t) ∧ 1 ≤ number 13 (R t)) ∧
      totalNonbase R ≤ 36 := by
  have both (t : Time) (ne : t ≠ 1) :
      1 ≤ number 11 (R t) ∧ 1 ≤ number 13 (R t) := by
    have l := lags.positive pair a ne
    have h := lags.swap.positive pair.swap b ne
    rcases a.lengths with rfl | rfl <;> rcases b.lengths with rfl | rfl <;> omega
  refine ⟨both,?_⟩
  have cap (t : Time) (ht : t ∈ offlags) : nonbase (R t) ≤ 2 := by
    have ne := (mem_erase.mp ht).1
    obtain ⟨M,mem,len,count⟩ := lags.selections pair ne
    obtain ⟨n,m⟩ := both t ne
    have := length_two M mem (n.trans_eq (count 11)) (m.trans_eq (count 13))
    have := correction_size pair lags ne
    omega
  have h := sum_le_sum cap
  rw [sum_const,offlags_card,← nonbase_sum lags] at h
  exact h

theorem common_total (pair : Pair k A B) (lags : InverseLags k A B R)
    (a : Mixed k q s A) (b : Mixed k r s B)
    (e : (totalLengthCount s R : ℝ) =
      2 * (s : ℝ) + 2 * (rowSum A * η + rowSum B * θ).re)
    (same : rowSum A = rowSum B → η = 1 ∧ θ = 1)
    (different : rowSum A ≠ rowSum B → (rowSum A * η + rowSum B * θ).re = 0) :
    CommonCounts q r s R := by
  let L := totalLengthCount s R
  let N := totalNonbase R
  have x (h : rowSum A = -1) (g : rowSum B = -1) :
      L + 4 = 2 * s := by
    obtain ⟨rfl,rfl⟩ := same (h.trans g.symm)
    have eq : (L : ℝ) + 4 = 2 * s := by
      change (totalLengthCount s R : ℝ) + 4 = 2 * s
      rw [e,h,g]
      norm_num
    exact_mod_cast eq
  have y (h : rowSum A = 1) (g : rowSum B = 1) :
      L = 2 * s + 4 := by
    obtain ⟨rfl,rfl⟩ := same (h.trans g.symm)
    have eq : (L : ℝ) = 2 * s + 4 := by
      change (totalLengthCount s R : ℝ) = _
      rw [e,h,g]
      norm_num
    exact_mod_cast eq
  have z (h : rowSum A ≠ rowSum B) : L = 2 * s := by
    rw [different h,mul_zero,add_zero] at e
    exact_mod_cast e
  have upper : (∑ t, (R t).length) + 2 * repeatedLags s R ≤ 108 ∧
      (s = 13 → L ≤ 18 + repeatedLags s R) ∧ L ≤ 18 + 2 * repeatedLags s R :=
    lags.totals pair a
  have budget : N + 36 ≤ ∑ t, (R t).length := lower_sum pair lags
  have shape := (a.data pair).1
  have shape' := (b.data pair.swap).1
  unfold CommonCounts
  change (q = 7 → r = 7 → s = 13 → L = 22 ∧ N ≤ 64) ∧
    (q ≠ r → L = 26 ∧ N ≤ 56) ∧ (q = 5 → r = 5 → L = 30 ∧ N ≤ 48) ∧
    (s = 11 → L = 26 ∧ N ≤ 64)
  rcases shape with ⟨q₁,s₁,ha⟩ | ⟨q₁,s₁,ha⟩ | ⟨q₁,s₁,ha⟩ <;>
    rcases shape' with ⟨r₁,s₂,hb⟩ | ⟨r₁,s₂,hb⟩ | ⟨r₁,s₂,hb⟩
  all_goals
    first
    | omega
    | have := x ha hb; omega
    | have := y ha hb; omega
    | have := z (by rw [ha,hb]; norm_num); omega

end Order19

end ConductorDescent.Statements
