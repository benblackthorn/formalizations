module

public import RFT41CaptureImage
import Mathlib.Topology.Algebra.MvPolynomial

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Filter Topology Decone Loss Deletion Compactness Fibre Escape
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

/-- Closure of the actual square pencil in its retained coordinates. -/
theorem close_rows {ι Λ : Type*} {F H : ι → MvPolynomial ι ℂ} {l : Filter Λ} [l.NeBot]
    {e : Λ → ℂ} {x : Λ → ι → ℂ} {q : ι → ℂ}
    (he : Tendsto e l (𝓝 0)) (hx : Tendsto x l (𝓝 q))
    (hz : ∀ᶠ a in l, x a ∈ solutions (fixedRows F H (e a))) :
    q ∈ solutions F := by
  intro i
  have hf := ((MvPolynomial.continuous_eval (F i)).tendsto q).comp hx
  have hh := ((MvPolynomial.continuous_eval (H i)).tendsto q).comp hx
  have ht : Tendsto (fun a => MvPolynomial.eval (x a) (F i) +
      e a * MvPolynomial.eval (x a) (H i)) l (𝓝 (MvPolynomial.eval q (F i))) := by
    simpa only [zero_mul, add_zero, Function.comp_apply] using hf.add (he.mul hh)
  have hs : Tendsto (fun _ : Λ => (0 : ℂ)) l (𝓝 (MvPolynomial.eval q (F i))) := by
    refine ht.congr' ?_
    filter_upwards [hz] with a ha
    simpa only [fixedRows, map_add, map_mul, MvPolynomial.eval_C] using ha i
  exact tendsto_nhds_unique hs tendsto_const_nhds

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
