module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

public section

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Matrix Equiv Equiv.Perm
open scoped BigOperators

/-- One fixed sorted-image fibre. The only sign is the ordinary permutation
of the five chosen columns, which becomes the row sign of the right minor. -/
theorem fixed_sorted_group {R : Type*} [CommRing R]
    (A : Matrix (Fin 5) (Fin 9) R) (B : Matrix (Fin 9) (Fin 5) R)
    (e : Fin 5 ↪ Fin 9) :
    (∑ σ : Equiv.Perm (Fin 5),
      (A.submatrix id (fun j => e (σ j))).det * ∏ j, B (e (σ j)) j) =
      (A.submatrix id e).det * (B.submatrix e id).det := by
  classical
  calc
    _ = ∑ σ : Equiv.Perm (Fin 5), (A.submatrix id e).det *
        (((Equiv.Perm.sign σ : ℤ) : R) * ∏ j, B (e (σ j)) j) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [show A.submatrix id (fun j => e (σ j)) =
        (A.submatrix id e).submatrix id σ from rfl, Matrix.det_permute']
      ac_rfl
    _ = _ := by
      rw [Matrix.det_apply' (B.submatrix e id), Finset.mul_sum]; rfl

/-- Same physical set of exponent values; no quotient of the original columns. -/
abbrev SameImage (e : Fin 5 ↪ Fin 9) :=
  {k : Fin 5 ↪ Fin 9 // Set.range (k : Fin 5 → Fin 9) = Set.range (e : Fin 5 → Fin 9)}

/-- Embedding obtained by precomposing a site embedding with a permutation. -/
@[expose] def imagePerm (e : Fin 5 ↪ Fin 9) (σ : Equiv.Perm (Fin 5)) : SameImage e := by
  refine ⟨σ.toEmbedding.trans e, ?_⟩
  ext x
  change (∃ i, e (σ i) = x) ↔ ∃ i, e i = x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨σ i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨σ.symm i,congrArg e (σ.apply_symm_apply i)⟩

theorem imagePerm_injective (e : Fin 5 ↪ Fin 9) : Function.Injective (imagePerm e) := by
  intro σ τ h
  apply Equiv.ext
  intro j
  apply e.injective
  exact congrArg (fun k : SameImage e => k.val j) h

theorem imagePerm_surjective (e : Fin 5 ↪ Fin 9) :
    Function.Surjective (imagePerm e) := by
  intro k
  have in_range (j : Fin 5) : k.val j ∈ Set.range (e : Fin 5 → Fin 9) := by
    exact Set.mem_of_mem_of_subset (Set.mem_range_self j) (le_of_eq k.property)
  let f : Fin 5 → Fin 5 := fun j => Classical.choose (in_range j)
  have read (j : Fin 5) : e (f j) = k.val j := Classical.choose_spec (in_range j)
  have inj : Function.Injective f := by
    intro i j h
    exact k.val.injective ((read i).symm.trans ((congrArg e h).trans (read j)))
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨σ, Subtype.ext ?_⟩
  apply Function.Embedding.ext
  exact read

/-- Explicit fixed-image fibre equivalence. Its forward arrow is k=e∘σ,
matching precisely the column sign in fixed_sorted_group. -/
@[expose] noncomputable def sameImagePermEquiv (e : Fin 5 ↪ Fin 9) :
    Equiv.Perm (Fin 5) ≃ SameImage e :=
  Equiv.ofBijective (imagePerm e) ⟨imagePerm_injective e,imagePerm_surjective e⟩

theorem sameImagePermEquiv_apply (e : Fin 5 ↪ Fin 9) (σ : Equiv.Perm (Fin 5)) (j : Fin 5) :
    (sameImagePermEquiv e σ).val j = e (σ j) := rfl

end RF.CyclicRootRoles.At22.ZeroRepeat

end
