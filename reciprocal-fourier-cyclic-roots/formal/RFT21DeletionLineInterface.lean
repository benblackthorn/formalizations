module

public import RFT21DeletionWeightsInterface
public import RFT21DeletionReduceInterface
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

public section

/- Only the oriented product needs an inverse. No inverse to W_e
   is required, and the two actual endpoint weights are retained. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- Linear interpolation from the given weights to the residual weights. -/
@[expose] def segment (o e : ι) (w : ι → ℂ) (s : A) (i : ι) : A :=
  (1-s) * algebraMap ℂ A (w i) + s * algebraMap ℂ A (residual o e i)

/-- Product of the subset sums required to be invertible. -/
@[expose] def doors (o e : ι) (u : ι → A) : A :=
  ∏ H ∈ paid o e, ∑ i ∈ H, u i

theorem at_start (o e : ι) (w : ι → ℂ) : segment o e w (0 : ℂ) = w := by
  funext i
  simp only [segment,sub_zero,one_mul,zero_mul,add_zero]; rfl

theorem at_end (o e : ι) (w : ι → ℂ) : segment o e w (1 : ℂ) = residual o e := by
  funext i
  simp only [segment,sub_self,zero_mul,one_mul,zero_add]; rfl

theorem segment_total {w : ι → ℂ} (ok : Admissible w) (o e : ι) (s : A) :
    (∑ i, segment o e w s i) = 0 := by
  simp only [segment,Finset.sum_add_distrib,← Finset.mul_sum,← map_sum,
    ok.1,residual_total,map_zero,mul_zero,add_zero]

theorem endpoints {w : ι → ℂ} (ok : Admissible w) (o e : ι) :
    doors o e (segment o e w (0 : ℂ)) ≠ 0 ∧ doors o e (segment o e w (1 : ℂ)) ≠ 0 := by
  rw [at_start,at_end]
  unfold doors
  constructor
  · apply Finset.prod_ne_zero_iff.mpr
    intro H hh
    obtain ⟨hit,miss,_⟩ := mem_paid.mp hh
    apply ok.2 H hit
    intro hu
    exact miss (hu.symm ▸ Finset.mem_univ o)
  · apply Finset.prod_ne_zero_iff.mpr
    exact fun _ hh => residual_paid hh

omit [Algebra ℂ A] in
theorem unit_at {o e : ι} {u : ι → A}
    (inv : ∃ r : A, r * doors o e u = 1)
    {H : Finset ι} (hh : H ∈ paid o e) : ∃ r : A, r * (∑ i ∈ H, u i) = 1 := by
  obtain ⟨r,hr⟩ := inv
  refine ⟨r * (∏ J ∈ (paid o e).erase H, ∑ i ∈ J, u i),?_⟩
  rw [mul_assoc,mul_comm _ (∑ i ∈ H, u i),
    Finset.mul_prod_erase (paid o e) (fun J => ∑ i ∈ J, u i) hh]
  exact hr

omit [Algebra ℂ A] in
theorem stage_of_product {V : Submodule ℂ (ι → ℂ)} {o e : ι} {u : ι → A}
    (ne : e ≠ o) (col : spike e ∉ V) (nonloop : ∃ v : V, v.val e ≠ 0)
    (inv : ∃ r : A, r * doors o e u = 1) : Stage V o e u := by
  refine ⟨ne,col,nonloop,?_⟩
  intro H hit miss notOne
  exact unit_at inv (mem_paid.mpr ⟨hit,miss,notOne⟩)

end Deletion
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
