module

public import RFEscapeLift

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module Filter Topology LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ P.T)
  {Λ : Type*} {l : Filter Λ} {η : Λ → I → ℂ} {z : Λ → E}

theorem turn_limit (h : Approach D.ell D.w P.u l η z) (f : Dual ℂ E) :
    Tendsto (fun k => turn P b (tilt P b (z k)) f) l (𝓝 0) := by
  have ht (i : ι) : Tendsto (fun k => f (b i) * tilt P b (z k) i) l (𝓝 0) := by
    have hm : Tendsto (fun k => f (b i) * tilt P b (z k) i) l (𝓝 (f (b i) * 0)) :=
      tendsto_const_nhds.mul (tilt_limit P b h i)
    rwa [mul_zero] at hm
  simpa only [turn, smul_eq_mul, Finset.sum_const_zero] using
    (tendsto_finsetSum (f := fun i k => f (b i) * tilt P b (z k) i)
      (a := fun _ => (0 : ℂ)) Finset.univ (fun i _ => ht i))

theorem ray_limit (h : Approach D.ell D.w P.u l η z) (i : I) :
    Tendsto (fun k => ray P b (tilt P b (z k)) i) l (𝓝 (D.ell i P.v)) := by
  have hm : Tendsto (fun k => D.ell i P.v + turn P b (tilt P b (z k)) (D.ell i))
      l (𝓝 (D.ell i P.v + 0)) :=
    tendsto_const_nhds.add (turn_limit P b h (D.ell i))
  rw [add_zero] at hm
  exact hm

theorem normal_limit (h : Approach D.ell D.w P.u l η z) :
    Tendsto (fun k => normal P b (η k) (z k)) l (𝓝 (D.normal P.u P.v)) := by
  rw [← normal_at P b]
  refine tendsto_finsetSum
    (f := fun i k => η k i • (ray P b (tilt P b (z k)) i * denoms P (z k) i))
    (a := fun i => D.w i • (ray P b (0 : ι → ℂ) i * invAt P i)) D.Rᶜ ?_
  intro i _
  have hr : ray P b (0 : ι → ℂ) i = D.ell i P.v := by simp [ray, turn]
  rw [hr]
  exact (h.weight i).mul ((ray_limit P b h i).mul (denom_limit P h i))

theorem lift_limit (h : Approach D.ell D.w P.u l η z) (hk : D.normal P.u P.v ≠ 0) :
    Tendsto (fun k => liftRows P b (η k) (z k)) l (𝓝 (marked P)) := by
  apply tendsto_pi_nhds.mpr
  rintro (tag | (i | j))
  · cases tag
    · exact radius_limit P h
    · exact (normal_limit P b h).inv₀ hk
  · exact tilt_limit P b h i
  · exact denom_limit P h j

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
