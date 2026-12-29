module

public import RFT41OrdinaryGauge
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Dual ℂ E) (j : I)

/-- Signed codimension contribution of a subset of projective rows. -/
noncomputable abbrev projectiveTerm (J : Finset I) : ℤ :=
  (-1 : ℤ) ^ J.card * ((finrank ℂ E : ℤ) - finrank ℂ (spanRows L J))

/-- Alternating sum of nonemptiness indicators of affine intersections. -/
noncomputable abbrev affineSum (K : Finset I) (s : Set E) : ℤ :=
  ∑ J ∈ K.powerset, (-1 : ℤ) ^ J.card * hit (flat L j J ∩ s)

omit [Fintype I] in
theorem paired (J : Finset I) (hj : j ∉ J) :
    projectiveTerm L J + projectiveTerm L (insert j J) =
      (-1 : ℤ) ^ J.card * hit (flat L j J) := by
  by_cases hm : L j ∈ spanRows L J
  · have hr : spanRows L (insert j J) = spanRows L J := by
      rw [spanRows, Finset.coe_insert, Set.image_insert_eq]
      exact Submodule.span_insert_eq_span hm
    have hn : ¬(flat L j J).Nonempty := fun e => (flat_iff L j J).mp e hm
    rw [projectiveTerm, projectiveTerm, Finset.card_insert_of_notMem hj,
      pow_succ, hr, hit, ite_eq_right hn]
    ring
  · have hr : finrank ℂ (spanRows L (insert j J)) = finrank ℂ (spanRows L J) + 1 := by
      rw [spanRows, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
      exact Submodule.finrank_sup_span_singleton hm
    rw [projectiveTerm, projectiveTerm, Finset.card_insert_of_notMem hj,
      pow_succ, hr, Nat.cast_add, hit, ite_eq_left ((flat_iff L j J).mpr hm)]
    ring

/-- No essentiality, distinctness or weight assumption. The projective
sum is paired by the original label j, not by coincident intersections. -/
theorem signed_from_chart :
    signedBeta L =
      (-1 : ℤ) ^ (finrank ℂ E - 1) * affineSum L j (Finset.univ.erase j) Set.univ := by
  have hs := Finset.sum_powerset_insert (Finset.notMem_erase j Finset.univ) (projectiveTerm L)
  rw [Finset.insert_erase (Finset.mem_univ j), Finset.powerset_univ,
    ← Finset.sum_add_distrib] at hs
  unfold signedBeta
  refine congrArg (fun z : ℤ => (-1 : ℤ) ^ (finrank ℂ E - 1) * z) ?_
  refine hs.trans (Finset.sum_congr rfl ?_)
  intro J hJ
  rw [Set.inter_univ]
  exact paired L j J fun h =>
    Finset.notMem_erase j Finset.univ (Finset.mem_powerset.mp hJ h)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
