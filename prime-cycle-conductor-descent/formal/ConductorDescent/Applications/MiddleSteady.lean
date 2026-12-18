module

public import ConductorDescent.Applications.MiddleSteps
public import ConductorDescent.Applications.RefinementDense
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# A missing level forces both linear tests

If a middle level is absent in one row, the transform
of that level vanishes at both reciprocal frequencies.
Apply the scalar elimination in either order on the full
row, where both middle transforms are nonzero.
-/

public section

namespace ConductorDescent.MiddleMasks

open Motion Crossings HeightFactors

/-- Both interior positions of the interval are attained. -/
@[expose]
def Occupied (U : Heights) (a : ℤ) : Prop :=
  (∃ i, U i = a + 1) ∧ ∃ i, U i = a + 2

variable {K : Type*} [Field K] [CharP K 5] {ω : K} {j : ZMod 29}
variable {U V : Heights} {a b : ℤ}

theorem occupied (h : Band U a 3) (hf : Refinement.Full U) : Occupied U a := by
  have at_height (d : ℤ) (hd : a ≤ d) (hd' : d ≤ a + 3) : ∃ i, U i = d := by
    obtain ⟨i, hi⟩ := hf ⟨(d % 4).toNat, by omega⟩
    change U i % 4 = ((d % 4).toNat : ℤ) at hi
    have := h.limits i
    exact ⟨i, by omega⟩
  exact ⟨at_height _ (by omega) (by omega), at_height _ (by omega) (by omega)⟩

private theorem absent (ω : K) (j : ZMod 29) (he : ¬∃ i, V i = b) :
    hat ω j (level V b) = 0 := by
  have hn (i) : V i ≠ b := fun hi => he ⟨i, hi⟩
  simp [hat, level, hn]

private theorem balanced (hω : IsPrimitiveRoot ω 29) (hj : j ≠ 0)
    (h : Band U a 3) (g : Band V b 3) (hc : Counts 0 U V) (hv : ¬Occupied V b) :
    Balanced ω (classOne U a) (level U (a + 1)) (level U (a + 2)) j := by
  apply (steps hω hj h g hc).balance
  by_cases hr : ∃ i, V i = b + 1
  · have he : ¬∃ i, V i = b + 2 := fun hs => hv ⟨hr, hs⟩
    exact .inr ⟨absent _ _ he, absent _ _ he⟩
  exact .inl ⟨absent _ _ hr, absent _ _ hr⟩

theorem necessary (h : Band U a 3) (g : Band V b 3) (hc : Counts 0 U V)
    (hu : Occupied U a) (hv : ¬Occupied V b) :
    Steady (classOne U a) (level U (a + 1)) (level U (a + 2)) ∧
    Steady (classTwo U a) (level U (a + 2)) (level U (a + 1)) := by
  have : NeZero (↑(29 : ℕ) : ZMod 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot
    (AlgebraicClosure (ZMod 5)) 29
  have hb := fun j hj => balanced hω (j := j) hj h g hc hv
  refine ⟨steady hω hb (fun j hj => spectrum hω hj hc.first hu.2 h.low (by omega)),
    steady hω ?_ (fun j hj => spectrum hω hj hc.first hu.1 h.low (by omega))⟩
  intro j hj
  rw [Balanced, opposite hω hj h, opposite hω (neg_ne_zero.mpr hj) h]
  exact Balance.flip (hb j hj)

end ConductorDescent.MiddleMasks
