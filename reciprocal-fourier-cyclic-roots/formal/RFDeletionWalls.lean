module

public import RFDeletionWeights
import Mathlib.Data.Set.Finite.Lattice

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Deletion

open Module Filter Topology Escape Decone Loss

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  {w m : I → ℂ}

/-- Only a formerly nonzero sum becoming zero can create a bad
parameter. No choice or totalized division is needed. -/
abbrev wall (w m : I → ℂ) (J : Finset I) : Set ℂ :=
  {e | (∑ i ∈ J, w i) ≠ 0 ∧ (∑ i ∈ J, pencil w m e i) = 0}

omit [Fintype I] [DecidableEq I] in
theorem wall_finite (w m : I → ℂ) (J : Finset I) : (wall w m J).Finite := by
  apply Set.Subsingleton.finite
  intro x hx y hy
  have h := hx.2
  have k := hy.2
  rw [pencil_sum] at h k
  have hn : ∑ i ∈ J, m i ≠ 0 := by
    intro hz
    rw [hz, mul_zero, add_zero] at h
    exact hx.1 h
  exact mul_right_cancel₀ hn (add_left_cancel (h.trans k.symm))

/-- Parameters where the weight pencil fails the required condition. -/
abbrev bad (L : I → Dual ℂ E) (w m : I → ℂ) : Set ℂ :=
  {e | ¬ Good L (pencil w m e)}

omit [FiniteDimensional ℂ E] in
theorem bad_finite (hw : Good L w) (hm : ∑ i, m i = 0) : (bad L w m).Finite := by
  refine (Set.finite_iUnion (wall_finite w m)).subset ?_
  intro e he
  by_contra hv
  have retain (J : Finset I) (hn : ∑ i ∈ J, w i ≠ 0) :
      ∑ i ∈ J, pencil w m e i ≠ 0 :=
    fun h => hv (Set.mem_iUnion.mpr ⟨J, hn, h⟩)
  apply he
  refine ⟨?_, moving_total (admissible hw hm) hw.2.1 e, ?_⟩
  · intro i
    simpa only [Finset.sum_singleton] using retain {i} (by
      rw [Finset.sum_singleton]
      exact hw.1 i)
  · intro J ha
    have hz : ∑ i ∈ J, w i = 0 := by
      by_contra hn
      exact retain J hn ha.2.2.2.1
    exact hw.2.2 J ⟨ha.1, ha.2.1, ha.2.2.1, hz, ha.2.2.2.2⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Deletion
