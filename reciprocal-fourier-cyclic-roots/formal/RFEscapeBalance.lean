module

public import RFEscapeLimits

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module Filter Topology

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] (L : I → Module.Dual ℂ E)
  {Λ : Type*} {l : Filter Λ} {w : I → ℂ} {η : Λ → I → ℂ}
  {u : E} {z : Λ → E}

omit [FiniteDimensional ℂ E] in
theorem balance [l.NeBot] {R J : Finset I} (hr : Incident L u R)
    (hj : J ⊆ R) (hb : IsBlock L R J) (h : Approach L w u l η z) :
    ∑ i ∈ J, w i = 0 := by
  obtain ⟨p, hp, hq⟩ := hb
  have ht := tendsto_finsetSum (f := fun i k => η k i) (a := w) J (fun i _ => h.weight i)
  have hs := ht.add (exterior_limit L hr h p)
  rw [add_zero] at hs
  have hz : Tendsto (fun _ : Λ => (0 : ℂ)) l (𝓝 (∑ i ∈ J, w i)) := by
    apply hs.congr'
    exact h.solution.mono fun k hk => projected L hr hj (η k) hk.1 hk.2 p hp hq
  exact tendsto_nhds_unique hz tendsto_const_nhds

/-- A boundary limit gives a nonempty, proper, balanced connected
flat of the original arrangement. No genericity of the net is used. -/
theorem boundary_flat [l.NeBot] (hn : ∀ i, L i ≠ 0) (hu : u ≠ 0)
    {R : Finset I} (hr : Incident L u R) (hR : R.Nonempty) (h : Approach L w u l η z) :
    ∃ J : Finset I, J ⊆ R ∧ J.Nonempty ∧ FlatRows L J ∧ ProperRows L J ∧
      (∑ i ∈ J, w i) = 0 ∧ ConnectedRows L J := by
  obtain ⟨J, hj, hJ, hb, hf, hp, hc⟩ := component L hn hu hr hR
  exact ⟨J, hj, hJ, hf, hp, balance L hr hj hb h, hc⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
