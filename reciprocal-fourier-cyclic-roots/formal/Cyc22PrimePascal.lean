module

public import Cyc22PrimeSpecialize
import Mathlib.Data.Nat.Choose.Basic

public section

namespace Legendre.Kary.Signed.C22PrimeNewton

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton

noncomputable section

attribute [local instance] primeFact

theorem coeff_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : ℕ → R) (v i : ℕ) :
    φ (coeff x v i) = coeff (fun j => φ (x j)) v i := by
  induction v generalizing i with
  | zero =>
    cases i <;> simp [coeff]
  | succ v ih =>
    cases i <;> simp [coeff,map_add,map_mul,ih]

theorem coeff_pascal (v i : ℕ) :
    coeff (fun _ => (1 : F)) v i = (v.choose i : F) := by
  induction v generalizing i with
  | zero =>
    cases i with
    | zero => simp [coeff]
    | succ k => simp [coeff,Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ k)]
  | succ v ih =>
    cases i with
    | zero => simp [coeff,ih]
    | succ k => simp [coeff,ih,Nat.choose_succ_succ]

variable {β : Type*}

/-- The two parity blocks have independent node lists and share
the original column sign. -/
@[expose] def integralTable (a b : ℕ) (x y : ℕ → ℕ) (v l : β → ℕ) :
    Matrix (Fin a ⊕ Fin b) β (Polynomial ℤ) :=
  normalized a b (fun i => Polynomial.X ^ x i) (fun i => Polynomial.X ^ y i)
    v (fun j => (-1) ^ l j)

theorem table_image {R : Type*} [CommRing R] (w : R)
    (a b : ℕ) (x y : ℕ → ℕ) (v l : β → ℕ) :
    (integralTable a b x y v l).map (atValue w) =
      normalized a b (fun i => w ^ x i) (fun i => w ^ y i) v (fun j => (-1) ^ l j) := by
  apply Matrix.ext
  intro i j
  cases i with
  | inl k =>
    change atValue w (coeff (fun r => Polynomial.X ^ x r) (v j) k.val) = _
    simp only [coeff_map,map_pow,atValue_X]; rfl
  | inr k =>
    change atValue w (coeff (fun r => Polynomial.X ^ y r) (v j) k.val * (-1)^l j) = _
    simp only [map_mul,coeff_map,map_pow,map_neg,map_one,atValue_X]; rfl

/-- Binomial coefficient matrix with the second group of rows weighted by column signs. -/
@[expose] def pascal (a b : ℕ) (v l : β → ℕ) : Matrix (Fin a ⊕ Fin b) β F :=
  fun i j => Sum.elim (fun k : Fin a => ((v j).choose k.val : F))
    (fun k : Fin b => ((v j).choose k.val : F) * (-1)^l j) i

theorem table_one (a b : ℕ) (x y : ℕ → ℕ) (v l : β → ℕ) :
    (integralTable a b x y v l).map (atValue (1 : F)) = pascal a b v l := by
  rw [table_image]
  apply Matrix.ext
  intro i j
  cases i with
  | inl k =>
    change coeff (fun r => (1 : F) ^ x r) (v j) k.val = _
    simp only [one_pow,coeff_pascal]; rfl
  | inr k =>
    change coeff (fun r => (1 : F) ^ y r) (v j) k.val * (-1)^l j = _
    simp only [one_pow,coeff_pascal]; rfl

end

end Legendre.Kary.Signed.C22PrimeNewton
