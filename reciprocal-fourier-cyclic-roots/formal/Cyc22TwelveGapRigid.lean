module

public import Cyc22TwelveGapTrace
public import Cyc22TwelveGapScalar

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace Gap
open Polynomial

/-- The degree-five p=11 sign rigidity theorem. No coefficient search;
    R is any eight-element set of field labels. -/
theorem rigid {R : Finset K} (hR : R.card = 8)
    (H : K[X]) (hh : H.natDegree ≤ 5) (hs : ∀ x ∈ R, pm (H.eval x))
    (hn : H ≠ 1) (hm : H ≠ -1) :
    ∃ i ∉ R, H = eta i ∨ H = -eta i := by
  by_contra he
  obtain ⟨g⟩ := path_exists hR
  have outside (i : K) (hi : i ∉ R) : H ≠ eta i ∧ H ≠ -eta i :=
    ⟨fun e => he ⟨i,hi,Or.inl e⟩,fun e => he ⟨i,hi,Or.inr e⟩⟩
  have fa := g.finite_sq hR hh hs g.out_a (outside _ g.out_a).1 (outside _ g.out_a).2
  have fb := g.finite_sq hR hh hs g.out_b (outside _ g.out_b).1 (outside _ g.out_b).2
  have fc := g.finite_sq hR hh hs g.out_c (outside _ g.out_c).1 (outside _ g.out_c).2
  rw [g.product_a hR, eta_self, g.first] at fa
  rw [g.product_b hR, eta_self, eta_skew g.b g.a, g.first, g.second] at fb
  simp only [one_mul] at fb
  rw [g.product_c hR, eta_self, eta_skew g.c g.a, eta_skew g.c g.b, g.second] at fc
  refine scalar_block (H.coeff 5) (H.eval g.a) (H.eval g.b) (H.eval g.c)
    g.bend (∏ x ∈ R, H.eval x) g.bend_pm (all_pm hs)
    (g.norm3 hR hh hs) (g.infinity_sq hR hh hs hn hm) ?_ ?_ ?_
  · rw [← fa]
    unfold Path.bend
    ring
  · rw [← fb]
    ring
  · rw [← fc]
    unfold Path.bend
    ring

end Gap

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
