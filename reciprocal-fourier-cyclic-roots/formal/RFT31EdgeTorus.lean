module

public import RFT31EdgeExclusion

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre

open Filter Topology

variable {I K : Type} [Fintype I] [Fintype K]
  {A B : K → I → ℂ} {w : K → ℂ} {u : I → ℂ}
  {α : Type} {l : Filter α} {z : α → I → ℂ}

theorem limit_torus [l.NeBot] (hd : dual A B) (hw : avoids (Fintype.card I) w)
    (hu : u ≠ 0) (hz : Tendsto z l (𝓝 u)) (h : ∀ᶠ a in l, torus A B w (z a)) :
    torus A B w u := by
  have hn := limit_nonzero hd hw hu hz h
  refine ⟨hn, ?_⟩
  intro k
  have hi : Tendsto (fun a => inverse (z a)) l (𝓝 (inverse u)) :=
    tendsto_pi_nhds.mpr fun i => (tendsto_pi_nhds.mp hz i).inv₀ (hn i)
  have hm := (read_tendsto A hz k).mul (read_tendsto B hi k)
  have he : (fun a => read A (z a) k * read B (inverse (z a)) k) =ᶠ[l]
      (fun _ => w k) :=
    h.mono fun a ha => ha.2 k
  exact tendsto_nhds_unique (hm.congr' he) tendsto_const_nhds

end Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre
