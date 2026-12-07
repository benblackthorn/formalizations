-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open scoped BigOperators

namespace Commons.LinearAlgebra.Projection

/- Projected-tail independence: E = EuclideanSpace ℝ (Fin n).  Let S be a real subspace of E
spanned by the independent family `u : Fin d → E`, and let `v : Fin r → E` complete `u` to an
R-independent family `Sum.elim u v : Fin d ⊕ Fin r → E`.  Then the orthogonal projections of
the `v j` onto the orthogonal complement of S are again R-linearly independent:

    LinearIndependent ℝ (fun j : Fin r => (Submodule.orthogonal S).starProjection (v j)).

A linear relation among the projected vectors lifts to a combination of the `v j`
in the kernel of the projection onto `Sᗮ`. That kernel is `S`, the span of the
`u i`. Express the combination in this span using
`Submodule.mem_span_range_iff_exists_fun`. Subtracting the two combinations gives a
relation in the independent family `Sum.elim u v`, so every coefficient of the
original relation is zero. -/
theorem linearIndependent_proj_complement {n d r : ℕ}
    (u : Fin d → EuclideanSpace ℝ (Fin n)) (v : Fin r → EuclideanSpace ℝ (Fin n))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hS : S = Submodule.span ℝ (Set.range u))
    (hf : LinearIndependent ℝ (Sum.elim u v)) :
    LinearIndependent ℝ (fun j : Fin r => (Submodule.orthogonal S).starProjection (v j)) := by
  classical
  let p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Submodule.orthogonal S).starProjection
  have hpker : p.ker = S := by
    simp [p, Submodule.ker_starProjection, Submodule.orthogonal_orthogonal]
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- p is linear, so p (∑ j, c j • v j) = ∑ j, c j • p (v j) = 0.
  have hpw : p (∑ j : Fin r, c j • v j) = 0 := by
    calc
      p (∑ j : Fin r, c j • v j) = ∑ j : Fin r, p (c j • v j) := by simp
      _ = ∑ j : Fin r, c j • p (v j) := by simp
      _ = 0 := by simpa [p] using hc
  -- Hence w := ∑ j, c j • v j lies in the kernel of p, which equals S = span (range u).
  have hwS : (∑ j : Fin r, c j • v j) ∈ S := by
    have hwker : (∑ j : Fin r, c j • v j) ∈ p.ker := (LinearMap.mem_ker).2 hpw
    simpa [hpker] using hwker
  have hwspan : (∑ j : Fin r, c j • v j) ∈ Submodule.span ℝ (Set.range u) := by
    simpa [hS] using hwS
  -- Membership in span (range u) gives coefficients a : Fin d → ℝ with w = ∑ i, a i • u i.
  rcases (Submodule.mem_span_range_iff_exists_fun (R := ℝ) (v := u)).mp hwspan with ⟨a, ha⟩
  -- The whole family Sum.elim u v is independent; use its fintype formulation.
  have hf' : ∀ g : Fin d ⊕ Fin r → ℝ,
      (∑ x : Fin d ⊕ Fin r, g x • Sum.elim u v x) = 0 →
        ∀ x : Fin d ⊕ Fin r, g x = 0 :=
    Fintype.linearIndependent_iff.mp hf
  -- The coefficients (Sum.elim (fun i => -a i) c) give a linear relation.
  have hrel : (∑ x : Fin d ⊕ Fin r,
      (Sum.elim (fun i : Fin d => -a i) c x) • Sum.elim u v x) = 0 := by
    calc
      (∑ x : Fin d ⊕ Fin r,
          (Sum.elim (fun i : Fin d => -a i) c x) • Sum.elim u v x)
          = (∑ i : Fin d, (-a i) • u i) + ∑ j : Fin r, c j • v j := by
              rw [Fintype.sum_sum_type]
              rfl
      _ = -(∑ i : Fin d, a i • u i) + (∑ j : Fin r, c j • v j) := by
              congr 1
              simp
      _ = 0 := by
              rw [ha]
              simp
  intro j
  exact hf' (Sum.elim (fun i : Fin d => -a i) c) hrel (Sum.inr j)

end Commons.LinearAlgebra.Projection
