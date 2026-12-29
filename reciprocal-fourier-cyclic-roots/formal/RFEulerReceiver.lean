module

public import RFEulerEmpty
import Mathlib.Analysis.Normed.Field.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Euler

open Module Filter Topology Escape Decone Loss

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} {w : I → ℂ}

/-- One and the same unbalanced fibre supplies both comparisons. -/
theorem on_patch (he : Essential L) (hd : Distinct L) (H : Hypotheses L w)
    (hv : VarchenkoUnbalancedInput L) (P : Patch L) :
    Module.Finite ℂ (P.Scheme w) ∧
      (finrank ℂ (P.Scheme w) : ℤ) = beta L - (Nat.card (Boundary L w) : ℤ) := by
  obtain ⟨a⟩ := plan_exists L H
  have hm := direction_good a P.j
  obtain ⟨ε, hw, ht, hu, hf, hlen⟩ := (generic_near P H (direction P.j) hm).exists
  refine ⟨(conservation P H (direction P.j) hm).1, eq_sub_iff_add_eq.mpr ?_⟩
  rw [← Nat.cast_add, ← hlen]
  exact hv he hd H.form_ne (pencil w (direction P.j) ε) hw ht hu P hf

/-- One unit of length at a balanced circuit. All subsets and all
dependences in the hypotheses belong to the original labelled forms.
The final subtraction is signed, not truncated. -/
theorem boundary_circuit_loss (L : I → Dual ℂ E) (w : I → ℂ)
    (he : Essential L) (hd : Distinct L) (hf : ∀ i, L i ≠ 0)
    (hw : ∀ i, w i ≠ 0) (ht : (∑ i, w i) = 0)
    (hc : ∀ R, Active L w R → RankCircuit L R)
    (hn : ∀ R, Active L w R → NormalWitness L w R)
    (hv : VarchenkoUnbalancedInput L) :
    CriticalLength L w (beta L - (Nat.card (Boundary L w) : ℤ)) :=
  ⟨has_decone_or_empty he hf w, on_patch he hd ⟨hf, hw, ht, hc, hn⟩ hv⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Euler
