module

public import CensusStatements
import FoldEnergy

public section

namespace Census

private def tenZeros (q : ℕ × ℕ) : List (Fin 10) :=
  (List.finRange 10).filter fun r =>
    decide (quotientError (digits (n := 50) q.1) (digits q.2) 10 r.val = 0)

private theorem mem_tenZeros (q : ℕ × ℕ) (r : Fin 10) : r ∈ tenZeros q ↔
    quotientError (digits (n := 50) q.1) (digits q.2) 10 r.val = 0 := by
  simp [tenZeros]

private def tenPatterns : List (List (Fin 10)) := [
    [2, 3, 7, 8], [1, 4, 6, 9], [1, 4, 6, 9],
    [0, 5], [0, 5], [0, 5],
    [0, 1, 4, 5, 6, 9], [0, 5], [],
    [1, 2, 3, 4, 6, 7, 8, 9], [], [1, 2, 3, 4, 6, 7, 8, 9],
    [0, 2, 3, 5, 7, 8], [0, 1, 4, 5, 6, 9], [0, 5],
    [2, 3, 7, 8], [], [0, 1, 4, 5, 6, 9],
    [0, 1, 4, 5, 6, 9], [0, 5], [0, 5],
    [], [0, 5], [1, 4, 6, 9],
    [2, 3, 7, 8], [0, 2, 3, 5, 7, 8], [0, 2, 3, 5, 7, 8],
    [1, 4, 6, 9], [0, 1, 4, 5, 6, 9], [],
    [], [0, 5], [0, 1, 4, 5, 6, 9],
    [0, 2, 3, 5, 7, 8], [0, 5], [],
    [0, 5], [], [1, 4, 6, 9],
    [0, 5]]

private theorem checkedPatterns : residuePairs.map tenZeros = tenPatterns := by
  decide +kernel

private theorem firstThree : ∀ s ∈ tenPatterns,
    ∃ r ∈ ([0, 1, 2] : List (Fin 10)), r ∉ s := by decide +kernel

private theorem noTwo : ∀ x y : Fin 10, ∃ s ∈ tenPatterns, x ∈ s ∧ y ∈ s := by
  decide +kernel

private theorem eight : ∀ q ∈ realResidues, ∀ r : Fin 8,
    quotientError (digits (n := 56) q.1) (digits q.2) 8 r.val =
      (if r = 0 then -48 else if r = 4 then 48 else 0 : IntegralEisenstein) := by
  decide +kernel

theorem quotientLagObstructions : QuotientLagObstructions := by
  refine ⟨?_, ?_, eight, nativeEightEnergy, realEightEnergy⟩
  · intro q hq
    have hm : tenZeros q ∈ residuePairs.map tenZeros := List.mem_map.mpr ⟨q, hq, rfl⟩
    rw [checkedPatterns] at hm
    obtain ⟨r, hr, hy⟩ := firstThree _ hm
    exact ⟨r, hr, fun h => hy ((mem_tenZeros q r).mpr h)⟩
  · intro x y
    obtain ⟨s, h, hx, hy⟩ := noTwo x y
    rw [← checkedPatterns] at h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    exact ⟨q, hq, (mem_tenZeros q x).mp hx, (mem_tenZeros q y).mp hy⟩

end Census
