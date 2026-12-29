module

public import RFT41C14GlobalTwo

public section

/- Independent j=1 branch: neither the j=0 shift nor the j=0 determinant is imported. The
normalized short transform is K(t)=ψ^(ut)−ψ^(vt); g is sent to 1, f to 0 by the later adapter.
-/
noncomputable section
namespace RF.T41.Fourteen.Newton.JOne

/-- Difference of two waves on the seven residues. -/
@[expose] def short (ψ : ℂ) (u v t : I) : ℂ := wave ψ (u*t) - wave ψ (v*t)

variable {ψ Δ : ℂ} {u v x y r s : I}

end RF.T41.Fourteen.Newton.JOne
