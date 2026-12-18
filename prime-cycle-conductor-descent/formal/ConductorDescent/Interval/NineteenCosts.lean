module

public import ConductorDescent.Interval.NineteenDistance
import Mathlib.Tactic.FinCases

/-!
# Bounds on the seven possible profiles

A bias at one fixes the first cost. The bound for two steps
then leaves two profiles, only one of them asymmetric, and
the three-step bound excludes every symmetric profile.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {e f : G → Fin 5} {t s : G} {i j d : Fin 5}
  {n : Fin 5 → ℕ}

theorem Profile.initial (h : Profile n) (high : n 1 = 22) : cost first n = 18 := by
  rw [first_cost,h.zero]
  have cases := h.shape
  unfold EvenBins Bins at cases
  omega

theorem Profile.double (h : Profile n) (low : cost second n ≤ 36) :
    n 1 = 1 ∧ (Bins n 1 15 15 1 ∨ Bins n 1 22 1 8) := by
  rw [second_cost,h.zero] at low
  rcases h.shape with (same | same | same) | a | b | c | d
  · unfold Bins at same; omega
  · unfold Bins at same; omega
  · exact ⟨same.1,.inl same⟩
  · unfold Bins at a; omega
  · exact ⟨b.1,.inr b⟩
  · unfold Bins at c; omega
  unfold Bins at d
  omega

theorem Profile.doubled (h : Profile n) (low : cost second n ≤ 36)
    (bias : ∃ i, Bias n i) : n 2 = 22 := by
  rcases (h.double low).2 with same | selected
  · obtain ⟨i,ne,high⟩ := bias
    unfold Bins at same
    fin_cases i <;> norm_num at ne <;> norm_num at high <;> omega
  exact selected.2.1

theorem Profile.triple (h : Profile n) (low : cost third n ≤ 58) : ∃ i, Bias n i := by
  apply h.group.resolve_left
  rw [third_cost,h.zero] at low
  unfold EvenBins Bins
  omega

theorem Profile.unique (h : Profile n) (a : Bias n i) (b : Bias n j) : i = j := by
  have all : ∑ d, n d = 38 := by
    rw [Fin.sum_univ_five,h.zero]
    have := h.total
    omega
  by_contra ne
  have few := sum_le_sum_of_subset (f := n) (subset_univ ({i,j} : Finset (Fin 5)))
  rw [sum_pair ne,all,a.2,b.2] at few
  omega

end ConductorDescent.Interval.Nineteen
