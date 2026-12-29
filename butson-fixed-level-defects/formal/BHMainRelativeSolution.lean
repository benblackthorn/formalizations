module

public import BHMainRelativeStatement
import BHMainPhysicalReadout
import BHMainTangentCore

public section

namespace BHMainRelative.Solution
open BHMain
open BHT11Levels (exceptional)
open BHT11Prime.MarkCut (marked)

private theorem full_set (k : ℕ) : shares k = Physical.ordinary k := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨I, f, n, H, h, e⟩
    let : Fintype I := f
    let : Nonempty I := n
    exact ⟨Physical.pack H, h, Physical.E_pos (Physical.pack H), e⟩
  · rintro ⟨M, h, _, e⟩
    exact ⟨M.ι, M.finite, M.inhabited, M.H, h, e⟩

private theorem cut_rank {I K : Type} [Fintype I] [Field K] (σ : K →+* ℂ)
    (H : Matrix I I ℂ) (a b : I) :
    cut σ H a b = Exceptional.held σ H a b := by
  change Module.finrank K ↥(Submodule.span K
    (↑(marked (Exceptional.space σ H) a b) : Set (Matrix I I K))) = _
  rw [Submodule.span_eq]; rfl

private theorem cut_set (k : ℕ) : dephased k = Physical.marked k := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨I, f, n, H, a, b, h, pos, e⟩
    let : Fintype I := f
    let : Nonempty I := n
    simp only [cut_rank] at pos e
    exact ⟨Physical.frame H a b, h, pos, e⟩
  · rintro ⟨F, h, pos, e⟩
    let := F.M.finite
    refine ⟨F.M.ι, F.M.finite, F.M.inhabited, F.M.H, F.a, F.b, h, ?_, ?_⟩
    · rw [cut_rank]
      exact pos
    · simp only [cut_rank]
      exact e

open scoped Classical in
theorem printed_claim :
    ∀ k : ℕ, 0 < k →
      (shares k).Nonempty ∧
      sInf (shares k) = (if exceptional k then 1 else 0) ∧
      (2 ≤ k → (dephased k).Nonempty ∧
        sInf (dephased k) = (if exceptional k then 1 else 0)) ∧
      (k = 1 → dephased k = ∅) ∧
      (¬ exceptional k → smallStraight k) := by
  intro k hk
  obtain ⟨nonempty, full, cutAt, empty, small⟩ := Physical.readout k hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [full_set]
    exact nonempty
  · rw [full_set]
    exact full
  · intro hk₂
    rw [cut_set]
    exact cutAt hk₂
  · intro one
    rw [cut_set]
    exact empty one
  · intro other ε pos
    obtain ⟨F, h, _, _, _, _, lt⟩ := (small other).1 ε pos
    exact ⟨F.M.ι, F.M.finite, F.M.inhabited, F.M.H, h, lt⟩

theorem answer : claim := by
  intro k hk
  obtain ⟨_, full, cutAt, empty, small⟩ := printed_claim k hk
  exact ⟨full, fun hk₂ => (cutAt hk₂).2, empty, small⟩

/-- Level five has a physical ratio strictly below one and infimum zero. -/
theorem printed_five :
    sInf (shares 5) = 0 ∧ ∃ x ∈ shares 5, x < 1 := by
  have h : ¬ exceptional 5 := by unfold exceptional; decide
  have e := (answer 5 (by decide)).1
  rw [ite_eq_right h] at e
  have nonempty := (printed_claim 5 (by decide)).1
  refine ⟨e, exists_lt_of_csInf_lt nonempty ?_⟩
  rw [e]
  exact zero_lt_one

end BHMainRelative.Solution
