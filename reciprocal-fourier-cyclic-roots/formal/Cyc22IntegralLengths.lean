module

public import Cyc22IntegralTest

/-! Coefficient tests in the two chart lengths, without sampling physical masks. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

theorem test8 {R : Keys} (hn : 8 ≤ R.card)
    {a0 a1 a2 a3 a4 a5 a6 a7 : F}
    (h : ∀ z ∈ R, a0 + a1 * z + a2 * z ^ 2 + a3 * z ^ 3 +
      a4 * z ^ 4 + a5 * z ^ 5 + a6 * z ^ 6 + a7 * z ^ 7 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧
      a5 = 0 ∧ a6 = 0 ∧ a7 = 0 := by
  let c : ℕ → F := fun i =>
    [a0, a1, a2, a3, a4, a5, a6, a7].getD i 0
  have e : ∀ z ∈ R, view c 8 z = 0 := by
    intro z hz
    rw [view, Finset.sum_range_succ _ 7,
      Finset.sum_range_succ _ 6,
      Finset.sum_range_succ _ 5,
      Finset.sum_range_succ _ 4,
      Finset.sum_range_succ _ 3,
      Finset.sum_range_succ _ 2,
      Finset.sum_range_succ _ 1, Finset.sum_range_one]
    simp [c, List.getD]
    exact h z hz
  have g := test c hn e
  exact ⟨g 0 (by decide),
    g 1 (by decide),
    g 2 (by decide),
    g 3 (by decide),
    g 4 (by decide),
    g 5 (by decide),
    g 6 (by decide),
    g 7 (by decide)⟩

theorem test10 {R : Keys} (hn : 10 ≤ R.card)
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : F}
    (h : ∀ z ∈ R, a0 + a1 * z + a2 * z ^ 2 + a3 * z ^ 3 +
      a4 * z ^ 4 + a5 * z ^ 5 + a6 * z ^ 6 + a7 * z ^ 7 +
      a8 * z ^ 8 + a9 * z ^ 9 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧
      a5 = 0 ∧ a6 = 0 ∧ a7 = 0 ∧ a8 = 0 ∧ a9 = 0 := by
  let c : ℕ → F := fun i =>
    [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9].getD i 0
  have e : ∀ z ∈ R, view c 10 z = 0 := by
    intro z hz
    rw [view, Finset.sum_range_succ _ 9,
      Finset.sum_range_succ _ 8,
      Finset.sum_range_succ _ 7,
      Finset.sum_range_succ _ 6,
      Finset.sum_range_succ _ 5,
      Finset.sum_range_succ _ 4,
      Finset.sum_range_succ _ 3,
      Finset.sum_range_succ _ 2,
      Finset.sum_range_succ _ 1, Finset.sum_range_one]
    simp [c, List.getD]
    exact h z hz
  have g := test c hn e
  exact ⟨g 0 (by decide),
    g 1 (by decide),
    g 2 (by decide),
    g 3 (by decide),
    g 4 (by decide),
    g 5 (by decide),
    g 6 (by decide),
    g 7 (by decide),
    g 8 (by decide),
    g 9 (by decide)⟩

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
