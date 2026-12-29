module

public import RFT41BalancedArrangement
public import RFT41OrdinaryDefinitions
import RFT41OrdinaryPrinted
import RFT41OrdinaryConformance
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A nonempty example for the ordinary circuit loss theorem.
The weights on the triangle and on its complement sum to zero separately.
The complement fails flatness because (z + x) − z = x. -/

public section
noncomputable section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary.FiveForms
open Module

/-- The weights in the order x, y, x + y, z, z + x. -/
@[expose] def integerWeights : Fin 5 → ℤ := ![1, 1, -2, 3, -3]

/-- The same weights as complex numbers in the printed theorem. -/
@[expose] def weights (i : Fin 5) : ℂ := integerWeights i

/-- The transverse vector, normalized by the circuit relation. -/
@[expose] def transverse : Fin 3 → ℂ := ![1, 1, 0]

/-- No label has weight zero. -/
private theorem weights_ne_zero (i : Fin 5) : weights i ≠ 0 := by
  fin_cases i <;> norm_num [weights, integerWeights]

/-- The entire arrangement has total weight zero. -/
private theorem total : ∑ i, weights i = 0 := by
  rw [show (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} by decide]
  norm_num [weights, integerWeights]

/-- The two proper nonempty zero sums are complementary. -/
private theorem zero_sums (R : Finset (Fin 5)) (h : ∑ i ∈ R, weights i = 0) :
    R = ∅ ∨ R = triangle ∨ R = {3, 4} ∨ R = Finset.univ := by
  have table : ∀ S : Finset (Fin 5), (∑ i ∈ S, integerWeights i) = 0 →
      S = ∅ ∨ S = triangle ∨ S = {3, 4} ∨ S = Finset.univ := by decide
  apply table R
  simpa only [weights, ← Int.cast_sum, Int.cast_eq_zero] using h

/-- The weighted evaluation of each relation summand on the transverse vector. -/
private theorem relation_value (i : Fin 5) (hi : i ∈ triangle) :
    coeff i * forms i transverse = weights i := by
  simp [triangle] at hi
  rcases hi with rfl | rfl | rfl <;> norm_num [coeff, forms, transverse, weights, integerWeights]

/-- A disjoint splitting forces each part of the dependence to vanish.
Evaluation on the transverse vector would give a zero sum on each part. -/
private theorem connected (K : Finset (Fin 5)) (sub : K ⊆ triangle) (ne : K.Nonempty)
    (dis : Disjoint (spanRows forms K) (spanRows forms (triangle \ K))) :
    K = triangle := by
  let part (S : Finset (Fin 5)) := ∑ i ∈ S, coeff i • forms i
  have inside (S : Finset (Fin 5)) : part S ∈ spanRows forms S :=
    Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (in_span hi)
  have cancel : part (triangle \ K) + part K = 0 :=
    (Finset.sum_sdiff sub).trans form_relation
  have vanish : part K = 0 := by
    apply Submodule.disjoint_def.mp dis _ (inside K)
    rw [eq_neg_of_add_eq_zero_right cancel]
    exact Submodule.neg_mem _ (inside _)
  have zero : ∑ i ∈ K, weights i = 0 := by
    rw [Finset.sum_congr rfl (fun i hi => (relation_value i (sub hi)).symm)]
    simpa only [part, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] using LinearMap.congr_fun vanish transverse
  have off : (3 : Fin 5) ∉ K := fun h => (show (3 : Fin 5) ∉ triangle by decide) (sub h)
  rcases zero_sums K zero with e | e | e | e
  · exact (ne.ne_empty e).elim
  · exact e
  · exact (off (by rw [e]; decide)).elim
  · exact (off (by rw [e]; decide)).elim

/-- The labelled triangle is a balanced flat and a circuit. -/
theorem balanced_circuit : balancedFlat forms weights triangle ∧ circuit forms triangle := by
  refine ⟨⟨⟨0, by decide⟩, closed_triangle, ?_, ?_, connected⟩, triangle_circuit⟩
  · exact triangle_rank ▸ Nat.lt_succ_self _
  · norm_num [triangle, weights, integerWeights]

/-- The other proper zero sum misses a form in its span. -/
private theorem only_triangle (R : Finset (Fin 5)) (h : balancedFlat forms weights R) :
    R = triangle := by
  rcases h with ⟨ne, flat, rank, zero, _⟩
  rcases zero_sums R zero with e | e | e | e
  · exact (ne.ne_empty e).elim
  · exact e
  · subst R
    have mem : forms 0 ∈ spanRows forms {3, 4} := by
      have eq : forms 0 = forms 4 - forms 3 := (add_sub_cancel_left (forms 3) (forms 0)).symm
      rw [eq]
      exact Submodule.sub_mem _ (in_span (by decide)) (in_span (by decide))
    have absent : (0 : Fin 5) ∉ ({3, 4} : Finset (Fin 5)) := by decide
    exact (absent (flat 0 mem)).elim
  · subst R
    rw [spanning, finrank_top, Subspace.dual_finrank_eq] at rank
    exact (lt_irrefl _ rank).elim

/-- The unique balanced circuit contributes exactly one unit of loss. -/
theorem one_flat : Nat.card {R : Finset (Fin 5) // balancedFlat forms weights R} = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  exact ⟨⟨triangle, balanced_circuit.1⟩,
    fun R => Subtype.ext (only_triangle R.val R.property)⟩

/-- The normal rate is −3. Both denominators on the complement are one. -/
theorem normal_rate :
    ∑ j ∈ triangleᶜ, weights j * (forms j transverse / forms j axis) = -3 := by
  rw [show triangleᶜ = ({3, 4} : Finset (Fin 5)) by decide]
  norm_num [forms, weights, integerWeights, transverse, axis]

/-- The normal witness uses the same coefficients as the circuit. -/
theorem triangle_normal : nonzeroNormal forms weights triangle := by
  refine ⟨coeff, axis, transverse, ⟨0, by decide, coeff_ne_zero 0 (by decide)⟩,
    relation, ?_, fun i hi => (axis_zero i).mpr hi, ?_, ?_⟩
  · intro eq
    have h := congrFun eq 2
    norm_num [axis] at h
  · intro i hi
    rw [eq_div_iff (coeff_ne_zero i hi), mul_comm]
    exact relation_value i hi
  · rw [normal_rate]
    norm_num

/-- All seven ordinary hypotheses hold at these same five weighted planes. -/
theorem singular_example :
    Tame (complement forms) ∧
    criticalLength forms weights
      ((-1 : ℤ) ^ (finrank ℂ (Fin 3 → ℂ) - 1) * ordChi (complement forms) -
        (Nat.card {R : Finset (Fin 5) // balancedFlat forms weights R} : ℤ)) :=
  singular_circuit_loss forms weights spanning distinct_kernels forms_ne_zero weights_ne_zero
    total (fun R h => (only_triangle R h).symm ▸ balanced_circuit.2)
    (fun R h => (only_triangle R h).symm ▸ triangle_normal)

/-- In dimension three the signed Euler characteristic has positive sign. -/
theorem loss_one :
    Tame (complement forms) ∧ criticalLength forms weights (ordChi (complement forms) - 1) := by
  have result := ordinary_conformance forms weights spanning distinct_kernels forms_ne_zero
    weights_ne_zero total (fun R h => (only_triangle R h).symm ▸ balanced_circuit.2)
      (fun R h => (only_triangle R h).symm ▸ triangle_normal)
  rw [finrank_pi, Fintype.card_fin, one_flat] at result
  norm_num at result
  exact result

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary.FiveForms
end
