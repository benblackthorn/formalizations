module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.GroupTheory.Perm.Fin

/-! Compute the characteristic polynomial of a cyclic permutation acting by row pullback. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapData

open Polynomial Equiv

/-- The row-pull convention, the transpose of the column rotation matrix. -/
theorem cycleRotation_charpoly (n : ℕ) (hn : 2 ≤ n) :
    (Matrix.of (fun i j : Fin n => if j = finRotate n i then (1 : ℂ) else 0)).charpoly =
      X ^ n - 1 := by
  classical
  let c : Equiv.Perm (Fin n) := finRotate n
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun i j => if i = c j then 1 else 0)
  have moved (i : Fin n) : c i ≠ i := by
    have hm : i ∈ c.supportFinset := by
      change i ∈ (finRotate n).supportFinset
      rw [supportFinset_finRotate_of_le hn]
      exact Finset.mem_univ _
    exact Equiv.Perm.mem_supportFinset_iff.mp hm
  have nc : (1 : Equiv.Perm (Fin n)) ≠ c := by
    let i : Fin n := ⟨0, by omega⟩
    intro e
    exact moved i (congrArg (fun p : Equiv.Perm (Fin n) => p i) e).symm
  have diag (i : Fin n) : A.charmatrix i i = (X : ℂ[X]) := by
    rw [Matrix.charmatrix_apply_eq]
    simp [A, (moved i).symm]
  have next (i : Fin n) : A.charmatrix (c i) i = (-1 : ℂ[X]) := by
    rw [Matrix.charmatrix_apply_ne A (c i) i (moved i)]
    simp [A]
  have off (i j : Fin n) (h₁ : i ≠ j) (h₂ : i ≠ c j) :
      A.charmatrix i j = 0 := by
    rw [Matrix.charmatrix_apply_ne A i j h₁]
    simp [A, h₂]
  have forced (σ : Equiv.Perm (Fin n))
      (ok : ∀ i, σ i = i ∨ σ i = c i) : σ = 1 ∨ σ = c := by
    by_cases stay : ∀ i, σ i = i
    · exact Or.inl (Equiv.ext stay)
    · obtain ⟨i, hi⟩ := not_forall.mp stay
      have advance (j : Fin n) (h : σ j = c j) : σ (c j) = c (c j) :=
        (ok (c j)).resolve_left (fun e => moved j (σ.injective (e.trans h.symm)))
      have walk (k : ℕ) : σ ((c ^ k) i) = c ((c ^ k) i) := by
        induction k with
        | zero => simpa using (ok i).resolve_left hi
        | succ k ih => simpa only [pow_succ', Equiv.Perm.mul_apply] using advance _ ih
      apply Or.inr
      apply Equiv.ext
      intro j
      have one : c.IsCycle := isCycle_finRotate_of_le hn
      obtain ⟨k, hk⟩ := one.exists_pow_eq (moved i) (moved j)
      simpa only [hk] using walk k
  have vanish (σ : Equiv.Perm (Fin n)) (hs : σ ∉ ({1,c} : Finset (Equiv.Perm (Fin n)))) :
      (∏ i : Fin n, A.charmatrix (σ i) i) = 0 := by
    by_contra nz
    have ok (i : Fin n) : σ i = i ∨ σ i = c i := by
      by_contra h
      obtain ⟨hj, hc⟩ := not_or.mp h
      apply nz
      exact Finset.prod_eq_zero (Finset.mem_univ i) (off _ _ hj hc)
    rcases forced σ ok with h | h
    · exact hs (by simp [h])
    · exact hs (by simp [h])
  have signR : ((Equiv.Perm.sign c : ℤˣ) : ℤ) = (-1 : ℤ) ^ (n - 1) := by
    change ((Equiv.Perm.sign (finRotate n) : ℤˣ) : ℤ) = _
    rw [sign_finRotate]
    simp
  have odd : (-1 : ℂ[X]) ^ (n - 1) * (-1 : ℂ[X]) ^ n = -1 := by
    rw [← pow_add, show n - 1 + n = 2 * (n - 1) + 1 by omega, pow_succ, pow_mul]
    norm_num
  have factor : A.charpoly = (X : ℂ[X]) ^ n - 1 := by
    rw [Matrix.charpoly, Matrix.det_apply]
    calc
      (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, A.charmatrix (σ i) i)
          = ∑ σ ∈ ({1,c} : Finset (Equiv.Perm (Fin n))),
                Equiv.Perm.sign σ • ∏ i, A.charmatrix (σ i) i := by
            refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
            intro σ _ hs
            rw [vanish σ hs, smul_zero]
      _ = (X : ℂ[X]) ^ n - 1 := by
        rw [Finset.sum_pair nc]
        have e₁ : (∏ i : Fin n, A.charmatrix ((1 : Equiv.Perm (Fin n)) i) i) = X ^ n := by
          simp only [Equiv.Perm.one_apply, diag, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin]
        have e₂ : (∏ i : Fin n, A.charmatrix (c i) i) = (-1 : ℂ[X]) ^ n := by
          simp [next]
        rw [e₁, e₂, Equiv.Perm.sign_one, one_smul, Units.smul_def, zsmul_eq_mul, signR,
          Int.cast_pow, Int.cast_neg, Int.cast_one, odd, sub_eq_add_neg]
  have flip : Matrix.of (fun i j : Fin n => if j = finRotate n i then (1 : ℂ) else 0) =
      Matrix.transpose A := by
    ext i j
    rfl
  rw [flip, Matrix.charpoly_transpose, factor]

end LegendrePairs.Order25.FifthCensus.GapData
end
