module

public import RFT41OrdinaryPair
public import RFT41OrdinaryCut
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Dual ℂ E) (j : I)

omit [FiniteDimensional ℂ E] in
theorem quad_sum {X : Type*} (A : Finset X) (D : X → Set E) (c : X → ℤ)
    (s : Set E) (f g : E →ₗ[ℝ] ℝ) :
    quad (fun u => ∑ x ∈ A, c x * hit (D x ∩ u)) s f g =
      ∑ x ∈ A, c x * quad hit (D x ∩ s) f g := by
  simp only [quad, Set.inter_assoc, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

omit [Fintype I] [FiniteDimensional ℂ E] in
/-- The labelled intersection polynomial obeys the eight-term *open*
cover recursion, before any topology of singular chains is used. -/
theorem affine_insert {K : Finset I} {i : I} (hi : i ∉ K)
    (s : Set E) (ho : IsOpen s) (hc : Convex ℝ s) :
    affineSum L j (insert i K) s =
      quad (affineSum L j K) s (realCut (L i)) (imagCut (L i)) := by
  have h := quad_sum K.powerset (flat L j) (fun J => (-1 : ℤ) ^ J.card)
    s (realCut (L i)) (imagCut (L i))
  refine Eq.trans ?_ h.symm
  rw [affineSum, Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro J hJ
  have hn : i ∉ J := fun he => hi (Finset.mem_powerset.mp hJ he)
  rw [cut_hit L j J s i ho hc, Finset.card_insert_of_notMem hn, pow_succ]
  ring

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
