module

public import RFEscapeClassification
public import RFDeconeExteriorFrame

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] (L : I → Module.Dual ℂ E)

/-- One witness of the normal hypothesis suffices. It uses the same
dependence in both the equations for v and the circuit itself. -/
abbrev NormalWitness (w : I → ℂ) (R : Finset I) : Prop :=
  ∃ (c : I → ℂ) (u v : E), (∃ i ∈ R, c i ≠ 0) ∧
    (∀ x, ∑ i ∈ R, c i * L i x = 0) ∧ u ≠ 0 ∧ (∀ i ∈ R, L i u = 0) ∧
    (∀ i ∈ R, L i v = w i / c i) ∧ (∑ j ∈ Rᶜ, w j * (L j v / L j u)) ≠ 0

/-- Nonzero forms and weights, balance and circuit conditions at every active set. -/
structure Hypotheses (w : I → ℂ) : Prop where
  form_ne : ∀ i, L i ≠ 0
  weight_ne : ∀ i, w i ≠ 0
  total : ∑ i, w i = 0
  circuit : ∀ R, Active L w R → RankCircuit L R
  nonzero : ∀ R, Active L w R → NormalWitness L w R

/-- A circuit frame with an exterior gauge and a nonzero normal value. -/
structure Entry (w : I → ℂ) (R : Finset I) where
  /-- Circuit realizing the active set with the specified forms and weights. -/
  D : Circuit I E
  labels : D.ell = L
  weights : D.w = w
  support : D.R = R
  /-- Boundary frame attached to that circuit. -/
  P : Frame D
  /-- Exterior label used to normalize the boundary frame. -/
  j : I
  outside : j ∈ D.Rᶜ
  gauge : P.α = (D.ell j P.u)⁻¹ • D.ell j
  normal_ne : D.normal P.u P.v ≠ 0

/-- Choice of a boundary entry for every active subset. -/
abbrev Plan (w : I → ℂ) := ∀ R : Finset I, Active L w R → Entry L w R

theorem plan_exists {w : I → ℂ} (H : Hypotheses L w) : Nonempty (Plan L w) := by
  have h (R : Finset I) (hR : Active L w R) : Nonempty (Entry L w R) := by
    obtain ⟨hr, hd, _⟩ := H.circuit R hR
    obtain ⟨c, u, v, hn, he, hu, hp, hv, hk⟩ := H.nonzero R hR
    let D : Circuit I E := ⟨L, w, H.weight_ne, H.total, R, hR.2.2.2.1, hR.2.1,
      hr, hd, c, hn, he⟩
    obtain ⟨a, ha⟩ := hR.1
    obtain ⟨P, j, _, hj, _, _, _, hK, hα⟩ := outside_patch D u hu hp a ha v hv hk
    exact ⟨⟨D, rfl, rfl, rfl, P, j, hj, hα, fun hz => hk (hK.symm.trans hz)⟩⟩
  exact ⟨fun R hr => Classical.choice (h R hr)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
