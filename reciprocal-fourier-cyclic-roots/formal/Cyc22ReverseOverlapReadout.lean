module

public import Cyc22ReverseOverlapRoots
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Build one right multiplier from the actual four free frequencies, common to every row. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

/-- The sign is fixed by the inverse wave in the omitted rows. -/
@[expose] def negative (E : Fin 4 → F) (i : Fin 4) : F := -E i

/-- Output of column j of the multiplier on the n-th power of the four signed frequencies. -/
@[expose] def response (E : Fin 4 → F) (G : Matrix (Fin 4) (Fin 4) F)
    (n : ℕ) (j : Fin 4) : F :=
  ∑ k, negative E k ^ n * G k j

/-- Factorial normalization of degrees zero through three on one centered frequency set. -/
structure Aligned (E : Fin 4 → F) (G : Matrix (Fin 4) (Fin 4) F) : Prop where
  centered : firstE (negative E) = 0
  low : ∀ (n : ℕ), n < 4 → ∀ j : Fin 4,
    response E G n j = if n = j.val then (j.val.factorial : F) else 0

theorem align {E : Fin 4 → F} (he : Function.Injective E) (hs : (∑ i, E i) = 0) :
    ∃ G, Aligned E G := by
  have hn : Function.Injective (negative E) := by
    intro i j h
    apply he
    simpa only [negative, neg_inj] using h
  let V := (Matrix.vandermonde (negative E)).transpose
  have unit : IsUnit V.det := by
    rw [show V.det = (Matrix.vandermonde (negative E)).det from Matrix.det_transpose _]
    exact isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hn)
  let L := Matrix.diagonal (fun j : Fin 4 => (j.val.factorial : F))
  refine ⟨V⁻¹ * L, ?_, ?_⟩
  · rw [firstE_sum]
    simp only [negative, Finset.sum_neg_distrib, hs, neg_zero]
  · intro n hn' j
    have leg := congrArg (fun A : Matrix (Fin 4) (Fin 4) F => A ⟨n, hn'⟩ j)
      (V.mul_nonsing_inv_cancel_left L unit)
    change (V * (V⁻¹ * L)) ⟨n, hn'⟩ j = L ⟨n, hn'⟩ j at leg
    rw [Matrix.mul_apply] at leg
    simp only [V, Matrix.transpose_apply, Matrix.vandermonde_apply] at leg
    refine leg.trans ?_
    simp only [L, Matrix.diagonal_apply]
    by_cases eq : n = j.val
    · subst n
      simp
    · have no : (⟨n, hn'⟩ : Fin 4) ≠ j := fun same => eq (congrArg Fin.val same)
      rw [ite_eq_right no, ite_eq_right eq]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
