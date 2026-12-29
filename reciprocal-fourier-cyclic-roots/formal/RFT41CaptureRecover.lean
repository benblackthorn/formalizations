module

public import RFT41CaptureImage

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Filter Topology Decone Loss Deletion Compactness Fibre Escape
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)

/-- No factor in this expression is divided by the new form. -/
noncomputable abbrev lastSlot (v : E) (w : I → ℂ) (z : E) : ℂ :=
  -(∑ i ∈ Finset.univ.erase d, w i / L i z * L i v) * L P.j z

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem choose_test (hd : L d ≠ 0) : ∃ v, L d v = 1 := by
  have h : ∃ v, L d v ≠ 0 := by
    by_contra hn
    apply hd
    apply LinearMap.ext
    exact fun v => Classical.byContradiction fun h => hn ⟨v, h⟩
  obtain ⟨v, hv⟩ := h
  exact ⟨(L d v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩

theorem recover (hj : P.j ≠ d) {v : E} (hv : L d v = 1)
    {ε : ℂ} {z : E} (hz : critical L (weights P d ε) z) :
    reading P d ε z (.inr d) = lastSlot P d v (weights P d ε) z := by
  let a := fun i => weights P d ε i / L i z * L i v
  have ht : ∑ i, a i = 0 := by
    change ∑ i, weights P d ε i / L i z * L i v = 0
    rw [← Escape.log_apply L (weights P d ε) z v, hz.2, LinearMap.zero_apply]
  have he := Finset.sum_erase_add Finset.univ a (Finset.mem_univ d)
  rw [ht] at he
  have hp : a d = -(∑ i ∈ Finset.univ.erase d, a i) :=
    eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)
  change P.invs (rescale P d ε (P.readings z)) d =
    -(∑ i ∈ Finset.univ.erase d, a i) * L P.j z
  rw [scale_y, ← hp]
  change ε * (L P.j z / L d z) = (weights P d ε d / L d z * L d v) * L P.j z
  rw [new_weight P d hj, hv, mul_one, div_eq_mul_inv, div_eq_mul_inv]
  ring

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
