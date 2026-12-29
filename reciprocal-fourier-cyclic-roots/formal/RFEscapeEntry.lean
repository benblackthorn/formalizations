module

public import RFEscapePlan
public import RFEscapeScale

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module Filter Topology LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] (L : I → Module.Dual ℂ E)
  {Λ : Type*} {l : Filter Λ} {w : I → ℂ} {η : Λ → I → ℂ}
  {u : E} {z : Λ → E}
  {R : Finset I} (A : Entry L w R)

theorem entry_incident (i : I) : L i A.P.u = 0 ↔ i ∈ R := by
  have hit := A.D.incident A.P.u_ne A.P.point i
  rw [A.labels, A.support] at hit
  exact hit

theorem entry_multiple (hu : u ≠ 0) (hr : Incident L u R) :
    ∃ c : ℂ, c ≠ 0 ∧ c • u = A.P.u := by
  have hc : A.D.common u := by
    intro i hi
    rw [A.labels]
    exact (hr i).mpr (A.support ▸ hi)
  obtain ⟨c, he⟩ := A.D.common_multiple hu hc A.P.point
  refine ⟨c, ?_, he⟩
  intro hz
  rw [hz, zero_smul] at he
  exact A.P.u_ne he.symm

theorem labelled_unique {S : Finset I} (B : Entry L w S)
    (c : ℂ) (hc : c ≠ 0) (he : c • A.P.u = B.P.u) : R = S := by
  apply Finset.ext
  intro i
  rw [← entry_incident L A i, ← entry_incident L B i, ← he, map_smul, smul_eq_mul,
    mul_eq_zero, or_iff_right hc]

theorem entry_net (h : Approach L w u l η z) (hu : u ≠ 0) (hr : Incident L u R) :
    ∃ c : ℂ, c ≠ 0 ∧ Approach A.D.ell A.D.w A.P.u l η (fun k => c • z k) := by
  obtain ⟨c, hc, he⟩ := entry_multiple L A hu hr
  refine ⟨c, hc, ?_⟩
  rw [A.labels, A.weights, ← he]
  exact scale_net L h c hc

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
