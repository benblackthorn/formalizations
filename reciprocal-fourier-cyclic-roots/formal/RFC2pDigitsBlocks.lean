module

public import RFC2pDigitsRemainder
public import RFC2pNewtonBlocks
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Divisibility.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.C2pNewton.Digits

open scoped BigOperators

noncomputable section

variable {R S β : Type*} [CommRing R] [CommRing S]

/-- Root powers at the specified residues. -/
@[expose] def points (n : ℕ) (w : R) (r : ℕ → ℕ) (i : Fin n) := w ^ r i.val

/-- Vandermonde matrix of the root powers shifted by minus one. -/
@[expose] def block (n : ℕ) (w : R) (r : ℕ → ℕ) :=
  Matrix.vandermonde (fun i : Fin n => points n w r i - 1)

/-- Block diagonal pair of shifted Vandermonde matrices. -/
@[expose] def readBlocks (a b : ℕ) (w : R) (r u : ℕ → ℕ) :
    Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R :=
  Matrix.fromBlocks (block a w r) 0 0 (block b w u)

/-- Column parity sign s is applied only to the odd block. -/
@[expose] def lifted (a b : ℕ) (w : R) (r u : ℕ → ℕ) (v : β → ℕ) (s : β → R) :
    Matrix (Fin a ⊕ Fin b) β R :=
  fun i j => Sum.elim (word (points a w r) (v j))
    (fun k => word (points b w u) (v j) k * s j) i

theorem map_lifted (φ : R →+* S) (a b : ℕ) (w : R)
    (r u : ℕ → ℕ) (v : β → ℕ) (s : β → R) :
    (lifted a b w r u v s).map φ = lifted a b (φ w) r u v (φ ∘ s) := by
  have h (n : ℕ) (f : ℕ → ℕ) : φ ∘ points n w f = points n (φ w) f := by
    funext i
    exact map_pow φ w (f i.val)
  apply Matrix.ext
  intro i j
  cases i <;> simp [lifted,map_word,h]

theorem factor [IsDomain R] (a b : ℕ) (w : R) (r u : ℕ → ℕ)
    (v : β → ℕ) (s : β → R) :
    raw a b (fun i => w ^ r i) (fun i => w ^ u i) v s =
      readBlocks a b w r u * lifted a b w r u v s := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  cases i with
  | inl i =>
    simp only [readBlocks,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
    exact (word_eval (points a w r) (v j) i).symm
  | inr i =>
    simp only [readBlocks,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply,zero_mul,Finset.sum_const_zero,zero_add]
    change points b w u i ^ v j * s j = ∑ k : Fin b,
      (points b w u i - 1)^k.val * (word (points b w u) (v j) k * s j)
    simp only [← mul_assoc,← Finset.sum_mul]
    rw [word_eval]

theorem read_power (a b : ℕ) (w : R) (r u : ℕ → ℕ) (i j : Fin a ⊕ Fin b) :
    (w-1)^degree j ∣ readBlocks a b w r u i j := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact pow_dvd_pow_of_dvd (sub_one_dvd_pow_sub_one w (r i.val)) _
    | inr j => exact dvd_zero _
  | inr i =>
    cases j with
    | inl j => exact dvd_zero _
    | inr j => exact pow_dvd_pow_of_dvd (sub_one_dvd_pow_sub_one w (u i.val)) _

end

end Legendre.Kary.Signed.C2pNewton.Digits
