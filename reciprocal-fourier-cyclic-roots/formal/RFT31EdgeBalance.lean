module

public import RFT31EdgeLimits

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre

open Filter Topology

variable {I K : Type} [Fintype I] [Fintype K]
  {A B : K → I → ℂ} {w : K → ℂ} {u : I → ℂ}
  {α : Type} {l : Filter α} {z : α → I → ℂ}

theorem total (hd : dual A B) (h : torus A B w u) :
    (∑ k, w k) = (Fintype.card I : ℂ) * (Fintype.card I : ℂ) := by
  have he : (∑ k, w k) = (∑ k, read A u k * read B (inverse u) k) :=
    Finset.sum_congr rfl fun k _ => (h.2 k).symm
  rw [he, hd u (inverse u)]
  have hm (i : I) : u i * inverse u i = 1 := mul_inv_cancel₀ (h.1 i)
  simp only [hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- The original labelled boundary equation, without dividing by
any spectral weight or imposing a stratum. -/
theorem balance [l.NeBot] (hd : dual A B) (hz : Tendsto z l (𝓝 u))
    (h : ∀ᶠ a in l, torus A B w (z a)) :
    (∑ k ∈ zeros (read A u), w k) = (Fintype.card I : ℂ) * ((zeros u).card : ℂ) := by
  obtain ⟨a, ha⟩ := h.exists
  have ht := (frozen_time hz h).const_mul (Fintype.card I : ℂ)
  have hf := frozen_frequency hz h
  have heq : (fun a => ∑ k, read A u k * read B (inverse (z a)) k) =ᶠ[l]
      (fun a => (Fintype.card I : ℂ) * ∑ i, u i * inverse (z a) i) :=
    Filter.Eventually.of_forall fun b => hd u (inverse (z b))
  have he := tendsto_nhds_unique (hf.congr' heq) ht
  rw [total hd ha, mul_sub] at he
  exact sub_right_inj.mp he

end Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre
