module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dual.Lemmas

public section

/-! One field-of-definition ingredient for the C22 support proof. Over a supplied infinite base
field, an extension-valued solution to finite linear row constraints can be replaced by a
base-valued word with exactly the same vanishing rows. Include both the input-coordinate rows
and the transform-coordinate rows to preserve both supports with one word. The base field, its
embedding and the coefficients over it are inputs, not constructed or asserted for a particular
q here. Reason: choose one base-linear functional on the extension that is nonzero at every
specified nonzero row value. At each induction step only finitely many scalar values are
forbidden. Applying that single functional commutes with the base-field coefficients in every
row. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

private theorem c22_exists_functional_nonzero_on_finite_values
    {K V J : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [Module.Projective K V] (S : Finset J) (v : J → V)
    (hNonzero : ∀ j ∈ S, v j ≠ 0) :
    ∃ l : V →ₗ[K] K, ∀ j ∈ S, l (v j) ≠ 0 := by
  classical
  revert hNonzero
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨0, by simp⟩
  | @insert a T _ha ih =>
    intro hNonzero
    obtain ⟨l, hT⟩ := ih (fun j hj => hNonzero j (Finset.mem_insert_of_mem hj))
    by_cases hA : l (v a) = 0
    · obtain ⟨m, hma⟩ := Module.Projective.exists_dual_ne_zero K
        (hNonzero a (Finset.mem_insert_self a T))
      let bad : Finset K := insert 0 (T.image (fun j => -(l (v j)) / m (v j)))
      obtain ⟨t, ht⟩ := bad.exists_notMem
      have ht0 : t ≠ 0 := fun h => ht (Finset.mem_insert.mpr (Or.inl h))
      refine ⟨l + t • m, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with hja | hjT
      · subst j
        simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hA, zero_add]
          using mul_ne_zero ht0 hma
      · by_cases hmj : m (v j) = 0
        · simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hmj, mul_zero,
            add_zero] using hT j hjT
        · intro hz
          have hs : l (v j) + t * m (v j) = 0 := by
            simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using hz
          have hMul : t * m (v j) = -(l (v j)) := eq_neg_of_add_eq_zero_right hs
          have hValue : t = -(l (v j)) / m (v j) := by
            rw [← hMul, mul_div_cancel_right₀ _ hmj]
          exact ht (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hjT, hValue.symm⟩))
    · refine ⟨l, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with hja | hjT
      · subst j
        exact hA
      · exact hT j hjT

/-- The finite base-field row family sees exactly the same zeros and
nonzeros for one descended word. The rows and columns are unchanged. -/
theorem c22FiniteLinearRows_exactZeroPattern_descends
    {K L I J : Type*} [Field K] [Infinite K] [Field L] [Algebra K L]
    [Fintype I] [Fintype J] (A : J → I → K) (x : I → L) :
    ∃ y : I → K, ∀ j : J,
      (∑ i : I, A j i * y i) = 0 ↔ (∑ i : I, algebraMap K L (A j i) * x i) = 0 := by
  classical
  let : Module.Projective K L := Module.Projective.of_basis (Module.Basis.ofVectorSpace K L)
  let v (j : J) : L := ∑ i : I, algebraMap K L (A j i) * x i
  let S := (Finset.univ : Finset J).filter (fun j => v j ≠ 0)
  have hNonzero (j : J) (hj : j ∈ S) : v j ≠ 0 := by
    change j ∈ (Finset.univ : Finset J).filter (fun k => v k ≠ 0) at hj
    exact (Finset.mem_filter.mp hj).2
  obtain ⟨l, hl⟩ := c22_exists_functional_nonzero_on_finite_values (K := K) S v hNonzero
  let y (i : I) : K := l (x i)
  have hEval (j : J) : l (v j) = ∑ i : I, A j i * y i := by
    dsimp only [v, y]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← Algebra.smul_def (A j i) (x i), map_smul, smul_eq_mul]
  refine ⟨y, fun j => ?_⟩
  change (∑ i : I, A j i * y i) = 0 ↔ v j = 0
  rw [← hEval j]
  constructor
  · intro h
    by_contra hv
    have hj : j ∈ S := by
      change j ∈ (Finset.univ : Finset J).filter (fun k => v k ≠ 0)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hv⟩
    exact hl j hj h
  · intro h
    rw [h, map_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
