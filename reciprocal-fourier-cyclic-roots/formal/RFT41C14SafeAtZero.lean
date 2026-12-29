module

public import RFT41C14SafeFinite

public section

/- This is conditional on exactly the four literal support tests,
   not on an integer count, rank-only prescreen or Huh's theorem. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Support
open scoped Classical
open Minor

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {V : Submodule ℂ (ι → ℂ)} {w : ι → ℂ}

theorem blocked (total : ∑ i, w i = 0) (no : NoPair V w)
    (H : Finset ι) (hn : H.Nonempty) (hp : H ≠ Finset.univ)
    (zero : (∑ i ∈ H, w i) = 0) : ¬ (Full V H ∧ Full (dual V) Hᶜ) := by
  have z := split_charge w H
  rw [total,zero,zero_add] at z
  obtain ⟨a,b⟩ := other hn hp
  have h := no _ a b z.symm
  rwa [show (Hᶜ)ᶜ = H by ext; simp] at h

theorem safe_scalar (nw : ∀ i, w i ≠ 0) (total : ∑ i, w i = 0) (no : NoPair V w) :
    Safe V w := by
  refine ⟨fun i => ⟨_,inv_mul_cancel₀ (nw i)⟩,?_⟩
  intro H hn hp
  by_cases h : (∑ i ∈ H, w i) = 0
  · exact Or.inr (blocked total no H hn hp h)
  · exact Or.inl ⟨_,inv_mul_cancel₀ h⟩

end Deletion.Support
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint

namespace RF.T41.Fourteen.PhysicalLength.Nonresonant
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion

theorem finite_central {q : ℂ} (safe : NoSupport q) :
    Module.Finite ℂ (atlas q central) :=
  Support.coords_finite (o:=origin) (Support.safe_scalar central_nonzero central_sum (no_pair safe))
    central_sum

end RF.T41.Fourteen.PhysicalLength.Nonresonant
