module

public import Mathlib.LinearAlgebra.Dimension.Constructions

public section

/- A finite homogeneous system over K. We keep the original column
labels as free coordinates, over K and after any field embedding. -/
namespace BHP3Rect.Pivot

variable {I K L : Type} [DecidableEq I] [Field K] [Field L]

/-- The chosen coordinates restrict to an identity submatrix. -/
@[expose] def Free (s : Finset I) (E : I → I → K) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, E i j = if i = j then 1 else 0

/-- Reconstruct a vector from free coordinates after extending the coefficient field. -/
@[expose] noncomputable def expand (σ : K →+* L) (s : Finset I)
    (E : I → I → K) (x : I → L) (i : I) : L :=
  ∑ j ∈ s, σ (E i j) * x j

variable {s : Finset I} {E : I → I → K}

theorem free_read (h : Free s E) (σ : K →+* L) (x : I → L) {i : I} (hi : i ∈ s) :
    expand σ s E x i = x i := by
  rw [expand,Finset.sum_eq_single i]
  · rw [h i hi i hi, ite_eq_left rfl, map_one,one_mul]
  · intro j hj hne
    rw [h i hi j hj, ite_eq_right (Ne.symm hne),map_zero,zero_mul]
  · exact fun hn => False.elim (hn hi)

omit [DecidableEq I] in
theorem same_free (σ : K →+* L) {x y : I → L} (h : ∀ j ∈ s, x j = y j) :
    expand σ s E x = expand σ s E y := by
  funext i
  exact Finset.sum_congr rfl (fun j hj => congrArg (fun a : L => σ (E i j) * a) (h j hj))

theorem free_twice (h : Free s E) (σ : K →+* L) (x : I → L) :
    expand σ s E (expand σ s E x) = expand σ s E x :=
  same_free σ (fun _ hj => free_read h σ x hj)

variable [Fintype I]

/-- Evaluate one linear constraint with coefficients mapped into the larger field. -/
@[expose] noncomputable def dot (σ : K →+* L) (w : I → K) (x : I → L) : L :=
  ∑ i : I, σ (w i) * x i

/-- Coefficient of the selected coordinate after composing a constraint with the expansion. -/
noncomputable def test (w : I → K) (E : I → I → K) (j : I) : K :=
  ∑ i : I, w i * E i j

omit [DecidableEq I] in
theorem test_expand (σ : K →+* L) (s : Finset I) (E : I → I → K)
    (w : I → K) (x : I → L) :
    dot σ w (expand σ s E x) = ∑ j ∈ s, σ (test w E j) * x j := by
  simp only [dot,expand,test,Finset.mul_sum,map_sum,map_mul,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

end BHP3Rect.Pivot
