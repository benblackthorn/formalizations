module

public import RFEscapeInterior
public import RFEscapeEntryCapture

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module Filter Topology LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] (L : I → Module.Dual ℂ E)
  {Λ : Type*} {l : Filter Λ} {w : I → ℂ} {η : Λ → I → ℂ}
  {u : E} {z : Λ → E}

/-- Every nonzero limit is either an ordinary critical solution, or
the point of its full labelled active flat. -/
theorem alternatives [l.NeBot] (H : Hypotheses L w) (hu : u ≠ 0)
    (h : Approach L w u l η z) :
    (Ordinary L u ∧ logForm L w u = 0) ∨
      ∃ R : Finset I, Incident L u R ∧ Active L w R := by
  by_cases ho : Ordinary L u
  · exact .inl ⟨ho, ordinary_limit L h ho⟩
  obtain ⟨R, hr⟩ := incident_exists L u
  have hR : R.Nonempty := by
    by_contra hn
    exact ho fun i hi => hn ⟨i, (hr i).mp hi⟩
  exact .inr ⟨R, hr, (classify L H.form_ne H.weight_ne H.total H.circuit hu hr hR h).1⟩

theorem special_limit [l.NeBot] (H : Hypotheses L w) (hu : u ≠ 0)
    (h : Approach L w u l (fun _ => w) z) :
    Ordinary L u ∧ logForm L w u = 0 := by
  rcases alternatives L H hu h with ho | ⟨R, hr, ha⟩
  · exact ho
  obtain ⟨a⟩ := plan_exists L H
  exact (entry_forbids_special L (a R ha) h hu hr).elim

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
