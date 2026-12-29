module

public import RFT31EdgeBoundary

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre

open Filter Topology

variable {I K : Type} [Fintype I] [Fintype K]
  {A B : K → I → ℂ} {w : K → ℂ} {u : I → ℂ}
  {α : Type} {l : Filter α} {z : α → I → ℂ}

omit [Fintype K] in
theorem read_tendsto (A : K → I → ℂ) (hz : Tendsto z l (𝓝 u)) (k : K) :
    Tendsto (fun a => read A (z a) k) l (𝓝 (read A u k)) :=
  tendsto_finsetSum (f := fun i a => A k i * z a i)
    (a := fun i => A k i * u i) Finset.univ fun i _ =>
      tendsto_const_nhds.mul (tendsto_pi_nhds.mp hz i)

theorem frozen {y : α → I → ℂ} {b : I → ℂ}
    (hz : ∀ i, Tendsto (fun a => z a i) l (𝓝 (u i)))
    (h : ∀ᶠ a in l, ∀ i, z a i * y a i = b i) :
    Tendsto (fun a => ∑ i, u i * y a i) l
      (𝓝 ((∑ i, b i) - ∑ i ∈ zeros u, b i)) := by
  classical
  rw [← outside_sum]
  exact tendsto_finsetSum (f := fun i a => u i * y a i)
    (a := fun i => if u i = 0 then 0 else b i) Finset.univ fun i _ =>
      fixed_product (hz i) (h.mono fun a ha => ha i)

omit [Fintype K] in
theorem frozen_time (hz : Tendsto z l (𝓝 u)) (h : ∀ᶠ a in l, torus A B w (z a)) :
    Tendsto (fun a => ∑ i, u i * inverse (z a) i) l
      (𝓝 ((Fintype.card I : ℂ) - ((zeros u).card : ℂ))) := by
  have he : ∀ᶠ a in l, ∀ i, z a i * inverse (z a) i = 1 :=
    h.mono fun _ ha i => mul_inv_cancel₀ (ha.1 i)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
    (frozen (z := z) (u := u) (y := fun a => inverse (z a)) (b := fun _ => 1)
      (tendsto_pi_nhds.mp hz) he)

theorem frozen_frequency (hz : Tendsto z l (𝓝 u))
    (h : ∀ᶠ a in l, torus A B w (z a)) :
    Tendsto (fun a => ∑ k, read A u k * read B (inverse (z a)) k) l
      (𝓝 ((∑ k, w k) - ∑ k ∈ zeros (read A u), w k)) :=
  frozen (z := fun a => read A (z a)) (u := read A u)
    (y := fun a => read B (inverse (z a))) (b := w)
    (read_tendsto A hz) (h.mono fun _ ha => ha.2)

end Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre
