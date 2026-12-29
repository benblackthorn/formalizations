module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- The two marks are in the original axes. Neither is chosen by a
   permutation, by a return component, or by a geometric normalization. -/
namespace BHT11Prime.MarkCut
open scoped ComplexConjugate

variable {I K : Type} [Field K]

/-- Members of the subspace vanishing on a specified row and column. -/
@[expose] def marked (L : Submodule K (Matrix I I K)) (a b : I) :
    Submodule K (Matrix I I K) where
  carrier := {X | X ∈ L ∧ (∀ j, X a j = 0) ∧ ∀ i, X i b = 0}
  zero_mem' := ⟨L.zero_mem, fun _ => rfl, fun _ => rfl⟩
  add_mem' := by
    rintro X Y ⟨hx,rx,cx⟩ ⟨hy,ry,cy⟩
    refine ⟨L.add_mem hx hy, ?_, ?_⟩
    · intro j
      change X a j + Y a j = 0
      rw [rx j, ry j, add_zero]
    · intro i
      change X i b + Y i b = 0
      rw [cx i, cy i, add_zero]
  smul_mem' := by
    rintro c X ⟨hx,rx,cx⟩
    refine ⟨L.smul_mem c hx, ?_, ?_⟩
    · intro j
      change c * X a j = 0
      rw [rx j, mul_zero]
    · intro i
      change c * X i b = 0
      rw [cx i, mul_zero]

theorem mem_marked (L : Submodule K (Matrix I I K)) (a b : I) (X : Matrix I I K) :
    X ∈ marked L a b ↔ X ∈ L ∧ (∀ j, X a j = 0) ∧ ∀ i, X i b = 0 := Iff.rfl

/-- One scalar per row and one per column other than the distinguished column. -/
abbrev Parameters (K : Type) (b : I) := (I → K) × ({j : I // ¬ j = b} → K)

/-- Read the marked column and the changes along the marked row from their intersection. -/
@[expose] def read (a b : I) (X : Matrix I I K) : Parameters K b :=
  (fun i => X i b, fun j => X a j.val - X a b)

section Insertion
variable [DecidableEq I]

/-- Extend the column parameters by zero at the distinguished column. -/
@[expose] def insertZero (b : I) (c : Parameters K b) (j : I) : K :=
  if h : j = b then 0 else c.2 ⟨j,h⟩

/-- Form the phase array by adding the row and column parameters. -/
@[expose] def strips (b : I) (c : Parameters K b) : Matrix I I K :=
  Matrix.of fun i j => c.1 i + insertZero b c j

/-- Subtract the fitted row and column phases to make the two marked lines zero. -/
@[expose] def project (a b : I) (X : Matrix I I K) : Matrix I I K :=
  X - strips b (read a b X)

theorem entry (a b : I) (X : Matrix I I K) (i j : I) :
    project a b X i j = X i j - X i b - X a j + X a b := by
  change X i j - (X i b + insertZero b (read a b X) j) = _
  by_cases h : j = b
  · subst j
    simp [insertZero]
  · rw [insertZero, dite_eq_right h]
    change X i j - (X i b + (X a j - X a b)) = _
    ring

end Insertion

variable [Fintype I]

/-- Orthogonality of every distinct pair of rows. -/
@[expose] def OffGram (H : Matrix I I ℂ) : Prop :=
  ∀ i t, i ≠ t → (∑ j, H i j * conj (H t j)) = 0

/-- Vanishing linearized inner products for all ordered pairs of distinct rows. -/
@[expose] def Ordered (σ : K →+* ℂ) (H : Matrix I I ℂ) (X : Matrix I I K) : Prop :=
  ∀ i t, i ≠ t → (∑ j, H i j * conj (H t j) * (σ (X i j) - σ (X t j))) = 0

theorem gauge_ordered [DecidableEq I] (σ : K →+* ℂ) {H : Matrix I I ℂ} (gram : OffGram H)
    (b : I) (c : Parameters K b) : Ordered σ H (strips b c) := by
  intro i t ne
  have diff (j : I) : σ (strips b c i j) - σ (strips b c t j) =
      σ (c.1 i) - σ (c.1 t) := by
    change σ (c.1 i + insertZero b c j) - σ (c.1 t + insertZero b c j) = _
    rw [map_add, map_add]
    ring
  simp only [diff]
  rw [← Finset.sum_mul, gram i t ne, zero_mul]

end BHT11Prime.MarkCut
