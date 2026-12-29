module

public import RFT31TwinStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Twin

open BoundaryFibre

variable {I K : Type} [Fintype I] [Fintype K]
  {A B : K → I → ℂ} {w : K → ℂ} {o : I} {x : I → ℂ}
  {k l : K} {q : Slots I}

omit [Fintype K] in
theorem readContinuous (A : K → I → ℂ) (k : K) :
    Continuous (fun x => read A x k) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact read_tendsto A Filter.tendsto_id k

omit [Fintype I] in
theorem radialContinuous (o : I) : Continuous (radial o) :=
  ((continuous_apply o).comp continuous_fst).mul ((continuous_apply o).comp continuous_snd)

omit [Fintype K] in
theorem jointClosed (A B : K → I → ℂ) (w : K → ℂ) (o : I) :
    IsClosed (joint A B w o) := by
  have h₁ : IsClosed {q : Slots I | q.1 ∈ closure (spherical A B w)} :=
    isClosed_closure.preimage continuous_fst
  have h₂ : IsClosed {q : Slots I | q.2 ∈ closure (spherical B A w)} :=
    isClosed_closure.preimage continuous_snd
  have ht : IsClosed {q : Slots I | ∀ i : I, q.1 i * q.2 i = radial o q} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_eq (radialContinuous i) (radialContinuous o))
  have hk : IsClosed {q : Slots I |
      ∀ k : K, read A q.1 k * read B q.2 k = radial o q * w k} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_eq
      (((readContinuous A k).comp continuous_fst).mul
        ((readContinuous B k).comp continuous_snd))
      ((radialContinuous o).mul continuous_const)
  exact h₁.inter (h₂.inter (ht.inter hk))

omit [Fintype K] in
theorem closureUnit (hx : x ∈ closure (spherical A B w)) : ‖x‖ = 1 := by
  have h : spherical A B w ⊆ {y | ‖y‖ = 1} := fun _ hy => hy.1
  exact closure_minimal h (isClosed_eq continuous_norm continuous_const) hx

omit [Fintype K] in
theorem closureCompact (A B : K → I → ℂ) (w : K → ℂ) :
    IsCompact (closure (spherical A B w)) := by
  apply (isCompact_sphere (0 : I → ℂ) 1).of_isClosed_subset isClosed_closure
  intro x hx
  rw [Metric.mem_sphere,dist_zero_right]
  exact closureUnit hx

omit [Fintype K] in
theorem jointCompact (A B : K → I → ℂ) (w : K → ℂ) (o : I) :
    IsCompact (joint A B w o) :=
  ((closureCompact A B w).prod (closureCompact B A w)).of_isClosed_subset
    (jointClosed A B w o) (fun _ h => ⟨h.1,h.2.1⟩)

end Legendre.Kary.Signed.Laurent.FourierNewton.Twin
