module

public import BHP9PrintedLink
public import BHP3OrderedCells
public import BHT11PrimeMarkSpace

public section

noncomputable section
namespace BHP9.Printed.Link
open scoped ComplexConjugate
open BHP3Rect.Numbered (rows)
open BHT11Prime.MarkCut (OffGram)

variable {I K : Type} [Fintype I] [Field K]
variable {A B : Matrix I I ℂ} (e : Link A B)

/-- Pull a tangent array back along the two permutations of the phase equivalence. -/
@[expose] def pull (X : Matrix I I K) : Matrix I I K :=
  Matrix.of fun i j => X (e.R i) (e.C j)

/-- Undo the row and column permutations on a tangent array. -/
def push (Y : Matrix I I K) : Matrix I I K :=
  Matrix.of fun i j => Y (e.R.symm i) (e.C.symm j)

omit [Fintype I] [Field K] in
theorem push_pull (X : Matrix I I K) : e.push (e.pull X) = X := by
  apply Matrix.ext
  intro i j
  change X (e.R (e.R.symm i)) (e.C (e.C.symm j)) = X i j
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

omit [Fintype I] [Field K] in
theorem pull_push (Y : Matrix I I K) : e.pull (e.push Y) = Y := by
  apply Matrix.ext
  intro i j
  change Y (e.R.symm (e.R i)) (e.C.symm (e.C j)) = Y i j
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

include e in
theorem gram (h : OffGram B) : OffGram A := by
  intro i k ne
  have z := e.weighted i k (fun _ => 1)
  simpa only [mul_one, h (e.R i) (e.R k) (fun p => ne (e.R.injective p)), mul_zero] using z

variable (σ : K →+* ℂ)

theorem pull_iff (X : Matrix I I K) :
    e.pull X ∈ rows σ A ↔ X ∈ rows σ B := by
  let w := fun i k j => σ (X (e.R i) j) - σ (X (e.R k) j)
  change (∀ i k, i ≠ k →
    (∑ j, A i j * conj (A k j) * w i k (e.C j)) = 0) ↔
    ∀ u v, u ≠ v →
      (∑ j, B u j * conj (B v j) * (σ (X u j) - σ (X v j))) = 0
  constructor
  · intro u i k ne
    obtain ⟨a, rfl⟩ := e.R.surjective i
    obtain ⟨b, rfl⟩ := e.R.surjective k
    have n : a ≠ b := fun h => ne (congrArg e.R h)
    have t := (e.weighted a b (w a b)).symm.trans (u a b n)
    exact (mul_eq_zero.mp t).resolve_left (e.active a b)
  · intro u i k ne
    exact (e.weighted i k (w i k)).trans
      ((congrArg (fun t : ℂ => (e.L i * conj (e.L k)) * t)
        (u (e.R i) (e.R k) (fun p => ne (e.R.injective p)))).trans (mul_zero _))

/-- Linear equivalence of the full row-equation spaces induced by the two permutations. -/
def ordered : ↥(rows σ B) ≃ₗ[K] ↥(rows σ A) where
  toFun X := ⟨e.pull X.val, (e.pull_iff σ X.val).mpr X.property⟩
  invFun Y := ⟨e.push Y.val, (e.pull_iff σ (e.push Y.val)).mp (by
    rw [e.pull_push]
    exact Y.property)⟩
  left_inv := fun X => Subtype.ext (e.push_pull X.val)
  right_inv := fun Y => Subtype.ext (e.pull_push Y.val)
  map_add' := by intro X Y; rfl
  map_smul' := by intro c X; rfl

include e in
theorem whole :
    Module.finrank K ↥(rows σ A) = Module.finrank K ↥(rows σ B) :=
  (e.ordered σ).finrank_eq.symm

end BHP9.Printed.Link
end
