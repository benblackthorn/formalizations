module

public import RFEscapeBalance

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module Filter Topology

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] (L : I → Module.Dual ℂ E)
  {Λ : Type*} {l : Filter Λ} {w : I → ℂ} {η : Λ → I → ℂ}
  {u : E} {z : Λ → E}

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem log_apply (w : I → ℂ) (u y : E) :
    logForm L w u y = ∑ i, w i / L i u * L i y := by
  simp only [logForm, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem ordinary_limit [l.NeBot] (h : Approach L w u l η z) (ho : Ordinary L u) :
    logForm L w u = 0 := by
  apply LinearMap.ext
  intro y
  change logForm L w u y = 0
  have ht : Tendsto (fun k => logForm L (η k) (z k) y) l (𝓝 (logForm L w u y)) := by
    simp only [log_apply]
    refine tendsto_finsetSum (f := fun i k => η k i / L i (z k) * L i y)
      (a := fun i => w i / L i u * L i y) Finset.univ ?_
    intro i _
    exact ((h.weight i).div (h.point (L i)) (ho i)).mul tendsto_const_nhds
  have hh : Tendsto (fun _ : Λ => (0 : ℂ)) l (𝓝 (logForm L w u y)) :=
    ht.congr' (h.solution.mono fun _ hk => DFunLike.congr_fun hk.2 y)
  exact tendsto_nhds_unique hh tendsto_const_nhds

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem incident_exists (u : E) : ∃ R : Finset I, Incident L u R := by
  classical
  refine ⟨Finset.univ.filter (fun i => L i u = 0), ?_⟩
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
