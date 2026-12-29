module

public import RFEscapeBalance

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module Filter Topology

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] (L : I → Module.Dual ℂ E)
  {Λ : Type*} {l : Filter Λ} {w : I → ℂ} {η : Λ → I → ℂ}
  {u : E} {z : Λ → E}

/-- The four qualifiers attach to the original labelled flat. -/
abbrev Active (w : I → ℂ) (J : Finset I) : Prop :=
  J.Nonempty ∧ FlatRows L J ∧ ProperRows L J ∧ (∑ i ∈ J, w i) = 0 ∧ ConnectedRows L J

/-- Rank n−1, independent one-label deletions and a nonzero dependence.
Coefficients outside the labelled set are immaterial. -/
abbrev RankCircuit (J : Finset I) : Prop :=
  finrank ℂ (rows L J) + 1 = finrank ℂ E ∧
  (∀ a ∈ J, LinearIndependent ℂ (fun i : ↥(J.erase a) => L i.val)) ∧
  ∃ c : I → ℂ, (∃ i ∈ J, c i ≠ 0) ∧ (∀ x, ∑ i ∈ J, c i * L i x = 0)

theorem as_circuit (hw : ∀ i, w i ≠ 0) (ht : ∑ i, w i = 0)
    {J : Finset I} (ha : Active L w J) (hc : RankCircuit L J) :
    ∃ D : Circuit I E, D.ell = L ∧ D.w = w ∧ D.R = J := by
  obtain ⟨hr, hd, c, hn, he⟩ := hc
  exact ⟨⟨L, w, hw, ht, J, ha.2.2.2.1, ha.2.1, hr, hd, c, hn, he⟩, rfl, rfl, rfl⟩

/-- A single component suffices. Its rank forces its common line to
have exactly its original labels, so no other component survives. -/
theorem classify [l.NeBot] (hn : ∀ i, L i ≠ 0) (hw : ∀ i, w i ≠ 0)
    (ht : ∑ i, w i = 0) (hc : ∀ J, Active L w J → RankCircuit L J)
    (hu : u ≠ 0) {R : Finset I} (hr : Incident L u R) (hR : R.Nonempty)
    (h : Approach L w u l η z) :
    Active L w R ∧ ∃ D : Circuit I E, D.ell = L ∧ D.w = w ∧ D.R = R ∧ D.common u := by
  obtain ⟨J, hj, hJ, hf, hp, hb, hq⟩ := boundary_flat L hn hu hr hR h
  have ha : Active L w J := ⟨hJ, hf, hp, hb, hq⟩
  obtain ⟨D, he, hD, hd⟩ := as_circuit L hw ht ha (hc J ha)
  have hdu : D.common u := by
    intro i hi
    rw [he]
    exact (hr i).mpr (hj (hd ▸ hi))
  have heq : D.R = R := by
    apply Finset.ext
    intro i
    rw [← D.incident hu hdu i, he, hr i]
  exact ⟨(hd.symm.trans heq) ▸ ha, D, he, hD, heq, hdu⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
