module

public import Cyc22LiveTurn

public section

/- Local tickets over the labelled matrix. No default rank, boolean
   "support failure", aggregate count or radial datum is a ticket. -/
noncomputable section
namespace Cyc22.LengthInterface.Boundary.Gate

/-- Triviality of the supported Fourier kernel. -/
@[expose] def Clear (q : ℂ) (A V : Finset G) : Prop :=
  ∀ f, Fault q A V f → f = 0

variable {q : ℂ} {A V : Finset G} {p : Pair}

theorem clear_iff (q : ℂ) (A V : Finset G) :
    Clear q A V ↔ V.card ≤ (subFourier q A V).rank := by
  rw [← not_lt, deficient]
  constructor
  · rintro h ⟨f,n,hf⟩
    exact n (h f hf)
  · intro h f hf
    by_contra n
    exact h ⟨f,n,hf⟩

end Cyc22.LengthInterface.Boundary.Gate
end
