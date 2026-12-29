module

public import RFT31EdgeStatement
public import Mathlib.Topology.Algebra.GroupWithZero

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre

open Filter Topology

open scoped Classical

variable {I : Type} [Fintype I]

/-- Indices of the zero coordinates of a vector. -/
noncomputable abbrev zeros (v : I → ℂ) : Finset I :=
  Finset.univ.filter (fun i => v i = 0)

theorem mem_zeros (v : I → ℂ) (i : I) : i ∈ zeros v ↔ v i = 0 := by
  simp only [zeros, Finset.mem_filter, Finset.mem_univ, true_and]

theorem outside_sum (v w : I → ℂ) :
    (∑ i : I, if v i = 0 then 0 else w i) =
      (∑ i, w i) - ∑ i ∈ zeros v, w i := by
  rw [zeros, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  split <;> simp

/-- Freeze only the first factor. If its limit vanishes, the product
is zero identically, regardless of the behaviour of the second factor. -/
theorem fixed_product {α : Type} {l : Filter α} {x y : α → ℂ} {u w : ℂ}
    (hx : Tendsto x l (𝓝 u)) (h : ∀ᶠ i in l, x i * y i = w) :
    Tendsto (fun i => u * y i) l (𝓝 (if u = 0 then 0 else w)) := by
  by_cases hu : u = 0
  · subst u
    simpa using
      (tendsto_const_nhds : Tendsto (fun _ : α => (0 : ℂ)) l (𝓝 0))
  rw [ite_eq_right hu]
  have ht : Tendsto (fun i => u / x i * w) l (𝓝 (u / u * w)) :=
    (tendsto_const_nhds.div hx hu).mul tendsto_const_nhds
  rw [div_self hu, one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hx.eventually_ne hu, h] with i hi he
  rw [← he, ← mul_assoc, div_mul_cancel₀ _ hi]

end Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre
