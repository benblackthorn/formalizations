module

public import ConductorDescent.Support.Nineteen.LagBudgets

/-!
# Summing over the eighteen nonzero lags
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary

namespace Order19

open Finset
open Interval.Nineteen (Pair)

variable {k q s : ℕ} {A B : Row} {R : Lags}

theorem length_sum (lags : InverseLags k A B R) :
    ∑ t, (R t).length = ∑ t ∈ offlags, (R t).length :=
  on_offlags List.length rfl lags

theorem nonbase_sum (lags : InverseLags k A B R) :
    totalNonbase R = ∑ t ∈ offlags, nonbase (R t) :=
  on_offlags nonbase rfl lags

theorem prime_sum (lags : InverseLags k A B R) (s : ℕ) :
    totalLengthCount s R = ∑ t ∈ offlags, number s (R t) :=
  on_offlags (number s) rfl lags

theorem double_sum (lags : InverseLags k A B R) (s : ℕ) :
    repeatedLags s R = ∑ t ∈ offlags, if 2 ≤ number s (R t) then 1 else 0 := by
  rw [repeatedLags,card_filter]
  exact on_offlags (fun L => if 2 ≤ number s L then 1 else 0) rfl lags

theorem lower_sum (pair : Pair k A B) (lags : InverseLags k A B R) :
    totalNonbase R + 36 ≤ ∑ t, (R t).length := by
  have localCap (t : Time) (ht : t ∈ offlags) :=
    correction_size pair lags (mem_erase.mp ht).1
  have h := sum_le_sum localCap
  rw [sum_add_distrib,sum_const,offlags_card,← nonbase_sum lags,← length_sum lags] at h
  exact h

theorem InverseLags.totals (lags : InverseLags k A B R) (pair : Pair k A B)
    (mixed : Mixed k q s A) :
    (∑ t, (R t).length) + 2 * repeatedLags s R ≤ 108 ∧
    (s = 13 → totalLengthCount s R ≤ 18 + repeatedLags s R) ∧
    totalLengthCount s R ≤ 18 + 2 * repeatedLags s R := by
  let D := fun t => if 2 ≤ number s (R t) then 1 else 0
  have limits (t) (ht : t ∈ offlags) :
      (R t).length + 2 * D t ≤ 6 ∧
      (s = 13 → number s (R t) ≤ 1 + D t) ∧ number s (R t) ≤ 1 + 2 * D t := by
    obtain ⟨a,b,c,d⟩ := lags.caps pair mixed (mem_erase.mp ht).1
    unfold D
    split <;> omega
  rw [length_sum lags,double_sum lags,prime_sum lags]
  refine ⟨?_,fun eq => ?_,?_⟩
  · have h := sum_le_sum (fun t ht => (limits t ht).1)
    rw [sum_add_distrib,← mul_sum,sum_const,offlags_card] at h
    exact h
  · have h := sum_le_sum (fun t ht => (limits t ht).2.1 eq)
    rw [sum_add_distrib,sum_const,offlags_card] at h
    exact h
  have h := sum_le_sum (fun t ht => (limits t ht).2.2)
  rw [sum_add_distrib,← mul_sum,sum_const,offlags_card] at h
  exact h

end Order19

end ConductorDescent.Statements
