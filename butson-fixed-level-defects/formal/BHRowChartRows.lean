module

public import BHP3OrderedCells

public import BHRowChartStatement

import Mathlib.Data.Fintype.BigOperators

/-! Across different outer rows the sum over outer columns vanishes before
any condition on the inner entries is used. Within one outer row the same
sum gives a nonzero multiple of the seed equations. -/

public section

namespace BHRowChart

open BHKarlsson BHT11Amplify
open BHPrintedPair.P8 (base)
open BHP3Rect.Numbered (rows)
open scoped ComplexConjugate

variable {I R : Type} [Field R] {K : Matrix I I ℂ}

/-- Copy one array per outer row, with no dependence on the outer column. -/
@[expose] def copyRows (X : I → Matrix (Fin 6) (Fin 6) R) : Array I R :=
  Matrix.of fun i j => X i.1 i.2 j.2

variable [Fintype I]

/-- Each independent choice of nearby Hadamard copies gives an actual Hadamard. -/
theorem family_hadamard (hK : hadamard K) {F : Point → Seed} {x : Parameters I}
    (hf : ∀ i, hadamard (Matrix.of (F (x i)))) :
    hadamard (Matrix.of (family K F x)) := by
  have flat (i j : Site I) : family K F x i j * conj (family K F x i j) = 1 := by
    rw [family, map_mul, mul_mul_mul_comm, hK.1, one_mul]
    exact (hf i.1).1 i.2 j.2
  refine ⟨flat, ?_, ?_⟩
  · intro i
    simp only [Matrix.of_apply, flat]
    simp
  · rintro ⟨i, a⟩ ⟨k, b⟩ ne
    trans (∑ j, K i j * conj (K k j)) * ∑ c, F (x i) a c * conj (F (x k) b c)
    · rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Matrix.of_apply, family, map_mul]
      ring
    · by_cases e : i = k
      · subst k
        have h : a ≠ b := fun h => ne (by rw [h])
        exact mul_eq_zero_of_right _ ((hf i).2.2 a b h)
      · rw [hK.2.2 i k e, zero_mul]

variable (σ : R →+* ℂ)

private theorem factor (K : Matrix I I ℂ) (X : I → Matrix (Fin 6) (Fin 6) R)
    (i k : I) (a b : Fin 6) :
    (∑ j, product K base (i, a) j * conj (product K base (k, b) j) *
      (σ (copyRows X (i, a) j) - σ (copyRows X (k, b) j))) =
    (∑ j, K i j * conj (K k j)) *
      ∑ c, base a c * conj (base b c) * (σ (X i a c) - σ (X k b c)) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [product, copyRows, Matrix.of_apply, map_mul]
  ring

/-- On the slice, the full tangent equations are independent seed equations. -/
theorem copy_tangent [Nonempty I] (hK : hadamard K) (X : I → Matrix (Fin 6) (Fin 6) R) :
    copyRows X ∈ rows σ (product K base) ↔ ∀ i, X i ∈ rows σ base := by
  constructor
  · intro h i a b ne
    have e := h (i, a) (i, b) (fun eq => ne (congrArg Prod.snd eq))
    rw [factor, hK.2.1] at e
    exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · rintro h ⟨i, a⟩ ⟨k, b⟩ ne
    rw [factor]
    by_cases e : i = k
    · subst k
      have hab : a ≠ b := fun h => ne (by rw [h])
      rw [h i a b hab, mul_zero]
    · rw [hK.2.2 i k e, zero_mul]

end BHRowChart
