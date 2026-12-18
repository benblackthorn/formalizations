module

public import ConductorDescent.NineMotion.AtThree
import ConductorDescent.NineMotion.FoldClose
import ConductorDescent.Applications.MiddleConclusion
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Two tests on four masks

Neither comparison uses the fifth-root phases or the odd-mask
address of the motion. In the first one the four factors are
levels in two products. In the second they are the four interior
levels of two rows of span three.
-/

public section

namespace ConductorDescent.NineMotion

open Motion HeightFactors

/-- If `ShortComparison` fails and the alphabet does not stabilize at 25, one
candidate motion has two full four-level intervals. -/
theorem span_three_of_failure (h : ¬StableFrom 2) (hn : ¬ShortComparison) :
    ∃ n < 327, ∃ U V, MinimalMotion.Candidate n U V ∧
      ∃ A B a b, Frame A B U V 5 ∧ Band U a 3 ∧ Band V b 3 ∧
        MiddleMasks.Occupied U a ∧ MiddleMasks.Occupied V b := by
  have : NeZero (↑(29 : ℕ) : ZMod 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot
    (AlgebraicClosure (ZMod 5)) 29
  obtain ⟨n, hi, U, V, hc, _, ⟨a, b, w, hl, hh, hu, hv, hx, hy, _, _, _, hs⟩,
    A, B, hf⟩ := (failure_iff_middle hω).mp h
  obtain rfl := Fold.only_three hn hi hc hf hl hh hu hv hx hy
  exact ⟨n, hi, U, V, hc, A, B, a, b, hf, hu, hv, hs rfl⟩

/-- Every failure requires either a short pair of products or a
matching pair of interior profiles. -/
theorem motion_comparisons (h : ¬StableFrom 2) :
    ShortComparison ∨ InteriorComparison := by
  by_cases hn : ShortComparison
  · exact Or.inl hn
  obtain ⟨_, _, _, _, _, _, _, _, _, hf, hu, hv, hx, hy⟩ := span_three_of_failure h hn
  exact at_three hf hu hv hx hy

theorem fixed_of_comparisons (hs : ¬ShortComparison) (hi : ¬InteriorComparison) :
    StableFrom 2 :=
  by_contradiction fun h => (motion_comparisons h).elim hs hi

end ConductorDescent.NineMotion
