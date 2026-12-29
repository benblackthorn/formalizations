module

public import RFT41OrdinarySection

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Dual ℂ E) (j : I)

omit [Fintype I] [FiniteDimensional ℂ E] in
/-- One complex condition on an actual affine intersection. The
constant case includes a repeated label, the zero restriction and
the empty section. No dimension regularity is imposed. -/
theorem cut_hit (J : Finset I) (s : Set E) (i : I) (ho : IsOpen s) (hc : Convex ℝ s) :
    quad hit (flat L j J ∩ s) (realCut (L i)) (imagCut (L i)) =
      hit (flat L j J ∩ s) - hit (flat L j (insert i J) ∩ s) := by
  rw [← insert_flat]
  by_cases hn : ∃ x ∈ flat L j J, ∃ y ∈ flat L j J, L i x ≠ L i y
  · obtain ⟨x, hx, y, hy, h⟩ := hn
    have he : L i (x - y) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr h
    let a := (L i (x - y))⁻¹
    have hr : L i (a • (x - y)) = 1 := by
      rw [map_smul, smul_eq_mul]
      exact inv_mul_cancel₀ he
    have hi : L i ((Complex.I * a) • (x - y)) = Complex.I := by
      rw [map_smul, smul_eq_mul, mul_assoc, show a * L i (x - y) = 1 from
        inv_mul_cancel₀ he, mul_one]
    have line (c : ℂ) := flex_inter (through L j hx hy c) (flex_open ho _)
    refine across ((flat_convex L j J).inter hc) (line a) (line (Complex.I * a)) ?_ ?_ ?_ ?_
    · exact (congrArg Complex.re hr).trans Complex.one_re
    · exact (congrArg Complex.im hr).trans Complex.one_im
    · exact (congrArg Complex.re hi).trans Complex.I_re
    · exact (congrArg Complex.im hi).trans Complex.I_im
  · have same (x : E) (hx : x ∈ flat L j J ∩ s) (y : E) (hy : y ∈ flat L j J ∩ s) :
        L i x = L i y := Classical.byContradiction fun h => hn ⟨x, hx.1, y, hy.1, h⟩
    exact parallel (fun x hx y hy => congrArg Complex.re (same x hx y hy))
      (fun x hx y hy => congrArg Complex.im (same x hx y hy))

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
