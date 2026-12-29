module

public import BHP7ScaledPivot

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

public section

/- The same column order controls both injections and both readings.
   The row map need not be increasing. Its order is part of N's type convention. -/
namespace Butson.EightGap.Spin.Scaled

variable {K J E : Type} [Field K] [Fintype J] [DecidableEq J]
  [Fintype E] [DecidableEq E] {r d : ℕ}

/-- Matrix selecting the coordinates listed by `f`. -/
@[expose] def pick {I : Type} (f : I → E) : Matrix I E K :=
  Matrix.of fun i x => if x = f i then 1 else 0

/-- Transpose of the selection matrix, placing coordinates at their prescribed positions. -/
@[expose] def put {I : Type} (f : I → E) : Matrix E I K :=
  Matrix.of fun x i => if x = f i then 1 else 0

/-- Physical column corresponding to a pivot index. -/
@[expose] def piv (e : (Fin r ⊕ Fin d) ≃ E) (i : Fin r) : E := e (Sum.inl i)
/-- Physical column corresponding to a free index. -/
@[expose] def free (e : (Fin r ⊕ Fin d) ≃ E) (j : Fin d) : E := e (Sum.inr j)

private theorem entry {I L : Type} (f : I → E) (g : L → E) (i : I) (j : L) :
    (pick (K := K) f * put (K := K) g) i j = if f i = g j then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [pick, put, Matrix.of_apply, ite_mul, zero_mul, one_mul, Fintype.sum_ite_eq']

theorem selectors (e : (Fin r ⊕ Fin d) ≃ E) :
    pick (K := K) (free e) * put (K := K) (free e) = 1 ∧
    pick (K := K) (free e) * put (K := K) (piv e) = 0 ∧
    put (K := K) (free e) * pick (K := K) (free e) +
      put (K := K) (piv e) * pick (K := K) (piv e) = 1 := by
  have hit (x y : Fin r ⊕ Fin d) : e x = e y ↔ x = y :=
    ⟨fun h => e.injective h, fun h => congrArg e h⟩
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    rw [entry, Matrix.one_apply]
    simp [free, hit]
  · apply Matrix.ext
    intro i j
    rw [entry]
    simp [free, piv, hit]
  · apply Matrix.ext
    intro i j
    obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨y, rfl⟩ := e.surjective j
    cases x <;> cases y <;>
      simp [Matrix.mul_apply, Matrix.one_apply, put, pick, piv, free, hit,
        eq_comm]

/-- Construct the pivot maps according to the prescribed column permutation. -/
noncomputable def ordered (e : (Fin r ⊕ Fin d) ≃ E) (ρ : Fin r → J)
    (N : Matrix (Fin r) (Fin r) K) (m : K) : PivotFrame K J E r d :=
  frame (put (piv e)) (put (free e)) (pick (piv e)) (pick (free e)) (pick ρ) N m

theorem ordered_pass (B : Matrix J E K) (e : (Fin r ⊕ Fin d) ≃ E) (ρ : Fin r → J)
    (N : Matrix (Fin r) (Fin r) K) (m : K) (hm : m ≠ 0)
    (pivot : N * (pick (K := K) ρ * B * put (K := K) (piv e)) =
      m • (1 : Matrix (Fin r) (Fin r) K))
    (schur : m • (B * put (K := K) (free e)) =
      B * put (K := K) (piv e) * (N * (pick (K := K) ρ * B * put (K := K) (free e)))) :
    (ordered e ρ N m).Pass B := by
  obtain ⟨vu, vc, cover⟩ := selectors (K := K) e
  exact pass B (put (piv e)) (put (free e)) (pick (piv e)) (pick (free e))
    (pick ρ) N m hm vu vc cover pivot schur

end Butson.EightGap.Spin.Scaled
