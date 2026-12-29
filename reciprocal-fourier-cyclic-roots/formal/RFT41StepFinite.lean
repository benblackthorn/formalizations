module

public import RFT41StepWeights
public import RFT41SliceRestriction
public import RFT41SliceDuplicate
import Mathlib.RingTheory.Finiteness.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre Escape Deletion Euler

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)

theorem erasure_finite (hj : P.j ≠ d) (hn : ∀ i, L i ≠ 0)
    (ho : Good (old L d) (oldW P d hj)) :
    Module.Finite ℂ (CoordRing (eraseRows P d)) := by
  have hn' : ∀ i, old L d i ≠ 0 := fun i => hn i.val
  let : Module.Finite ℂ ((lower P d hj).Scheme (oldW P d hj)) :=
    (same_length (lower P d hj) hn' ho ho).1
  exact Module.Finite.equiv (deletion P d hj).symm.toLinearEquiv

/-- Retain every old inverse. A zero restricted form either way,
including the old gauge itself, annihilates the whole quotient. -/
theorem slice_finite (hj : P.j ≠ d) (hn : L d ≠ 0)
    (hs : Good (sliced L d) (oldW P d hj)) :
    Module.Finite ℂ (CoordRing (sliceRows P d)) := by
  by_cases h : ∀ i, sliced L d i ≠ 0
  · obtain ⟨Q, _, ⟨e⟩⟩ := restriction_exists P d hj hn (h (lower P d hj).j)
    let : Module.Finite ℂ (Q.Scheme (oldW P d hj)) := (same_length Q h hs hs).1
    exact Module.Finite.equiv e.symm.toLinearEquiv
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact (duplicate P d hn (not_not.mp hi)).1

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
