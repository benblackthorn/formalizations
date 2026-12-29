module

public import BHP3PivotTransfer
public import BHP3OrderedCells

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

/-! Scalar slots to ordered matrix entries. The zero diagonal equations
are retained, and in every slot the k row has the negative sign. -/

noncomputable section
open BHP3Rect
open scoped ComplexConjugate
namespace Butson.SheetMeasure.Cyclo

variable {I J K L : Type} [Fintype I] [Field K] [Field L]

theorem all_rows (σ : K →+* ℂ) (H : Matrix I I ℂ) (X : Matrix I I K) :
    X ∈ Numbered.rows σ H ↔ ∀ i k,
      (∑ j, H i j * conj (H k j) * (σ (X i j) - σ (X k j))) = 0 := by
  constructor
  · intro h i k
    by_cases hik : i = k
    · subst k
      simp
    · exact h i k hik
  · exact fun h i k _ => h i k

variable [DecidableEq I]

/-- Coefficient of an entry in the signed difference of two weighted rows. -/
def incidence (w : J → I → I → I → K) (r : J × I × I) (p : I × I) : K :=
  (if p.1 = r.2.1 then w r.1 r.2.1 r.2.2 p.2 else 0) -
  (if p.1 = r.2.2 then w r.1 r.2.1 r.2.2 p.2 else 0)

private theorem hit (σ : K →+* L) (z : K) (Y : Matrix I I L) (i j : I) :
    (∑ t : I, σ (if t = i then z else 0) * Y t j) = σ z * Y i j := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [ite_eq_left rfl]
  · intro t _ hn
    rw [ite_eq_right hn, map_zero, zero_mul]

theorem dot_incidence (σ : K →+* L) (w : J → I → I → I → K)
    (Y : Matrix I I L) (a : J) (i k : I) :
    Pivot.dot σ (incidence w (a, i, k)) (Stack.flatten I L Y) =
      ∑ j, σ (w a i k j) * (Y i j - Y k j) := by
  change (∑ p : I × I, σ (incidence w (a, i, k) p) * Y p.1 p.2) = _
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro j _
  simp only [incidence, map_sub, sub_mul, Finset.sum_sub_distrib, hit, mul_sub]

theorem indexed (σ : K →+* L) (w : J → I → I → I → K)
    (Y : Matrix I I L) :
    (∀ i k a, (∑ j, σ (w a i k j) * (Y i j - Y k j)) = 0) ↔
    ∀ r, Pivot.dot σ (incidence w r) (Stack.flatten I L Y) = 0 := by
  constructor
  · rintro h ⟨a,i,k⟩
    rw [dot_incidence]
    exact h i k a
  · intro h i k a
    rw [← dot_incidence]
    exact h (a,i,k)

theorem transfer [Fintype J] (σ : K →+* ℂ) (w : J → I → I → I → K)
    (T : Submodule K (Matrix I I K)) (U : Submodule ℂ (Matrix I I ℂ))
    (ht : ∀ X, X ∈ T ↔ ∀ i k a, (∑ j, w a i k j * (X i j - X k j)) = 0)
    (hu : ∀ Y, Y ∈ U ↔ ∀ i k a, (∑ j, σ (w a i k j) * (Y i j - Y k j)) = 0) :
    Module.finrank K T = Module.finrank ℂ U := by
  apply Pivot.transfer σ (incidence w) (Stack.flatten I K) (Stack.flatten I ℂ) T U
  · exact fun X => (ht X).trans (indexed (RingHom.id K) w X)
  · exact fun Y => (hu Y).trans (indexed σ w Y)

end Butson.SheetMeasure.Cyclo
end
