module

public import Mathlib.LinearAlgebra.Vandermonde
public import Cyc22BandEight64NoHoleMonicBlocks

public section

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

/-- The sign depends on the physical column slot. Equal keys in
opposite layers retain opposite signs on both short rows. -/
@[expose] def bank {R : Type*} [CommRing R] (t : R)
    (a b : Fin 8 → ℕ) : Matrix (Fin 8) (Fin 8) R :=
  fun i j => if i.val < 6 ∨ j.val < 4 then t^(a i*b j) else -(t^(a i*b j))

theorem bank_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (t : R) (a b : Fin 8 → ℕ) :
    f.mapMatrix (bank t a b) = bank (f t) a b := by
  apply Matrix.ext
  intro i j
  change f (bank t a b i j) = _
  by_cases h : i.val < 6 ∨ j.val < 4 <;> simp [bank,h]

/-- Over the integer polynomial ring the determinant is divisible
by both within-block Vandermonde determinants. This is an exact
factorization before any specialization. -/
theorem bank_factor {R : Type*} [CommRing R] [Nontrivial R]
    (t : R) (a b : Fin 8 → ℕ) :
    (Matrix.vandermonde (fun i : Fin 6 => t^(a (i.castAdd 2)))).det *
      (Matrix.vandermonde (fun i : Fin 2 => t^(a (Fin.natAdd 6 i)))).det ∣
      (bank t a b).det := by
  let u : Fin 6 → R := fun i => t^(a (i.castAdd 2))
  let v : Fin 2 → R := fun i => t^(a (Fin.natAdd 6 i))
  let M : Matrix (Fin 8) (Fin 8) R := fun i j =>
    Fin.addCases (fun l : Fin 6 => remainder u (b j) l)
      (fun l : Fin 2 => if j.val < 4 then remainder v (b j) l else -remainder v (b j) l) i
  refine ⟨M.det,six_two_det (bank t a b) M
    (Matrix.vandermonde u) (Matrix.vandermonde v) ?_ ?_⟩
  · intro i j
    have low : (i.castAdd 2).val < 6 := i.isLt
    have h : (i.castAdd 2).val < 6 ∨ j.val < 4 := Or.inl low
    simp only [bank,ite_eq_left h,M,Fin.addCases_left,Matrix.vandermonde_apply]
    rw [interpolate,pow_mul]
  · intro i j
    have high : ¬ (Fin.natAdd 6 i).val < 6 :=
      Nat.not_lt.mpr (Nat.le_add_right 6 i.val)
    by_cases hj : j.val < 4
    · have h : (Fin.natAdd 6 i).val < 6 ∨ j.val < 4 := Or.inr hj
      simp only [bank,ite_eq_left h,M,Fin.addCases_right,
        ite_eq_left hj,Matrix.vandermonde_apply]
      rw [interpolate,pow_mul]
    · have h := not_or.mpr ⟨high,hj⟩
      simp only [bank,ite_eq_right h,M,Fin.addCases_right,ite_eq_right hj,
        Matrix.vandermonde_apply,mul_neg,Finset.sum_neg_distrib]
      rw [interpolate,pow_mul]

theorem vander_order {n : ℕ} (a : Fin n → ℕ) :
    (X - 1 : ℤ[X])^(∑ i : Fin n,(Finset.Ioi i).card) ∣
    (Matrix.vandermonde (fun i : Fin n => (X : ℤ[X])^(a i))).det := by
  rw [Matrix.det_vandermonde,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  rw [← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro j _
  rw [← C_1,dvd_iff_isRoot]
  simp [IsRoot.def]

/-- Fifteen long and one short factors. There is no distinctness
assumption across the blocks, where the dyad keys actually repeat. -/
theorem bank_order16 (a b : Fin 8 → ℕ) :
    (X - 1 : ℤ[X])^16 ∣ (bank X a b).det := by
  have h6 := vander_order (fun i : Fin 6 => a (i.castAdd 2))
  have h2 := vander_order (fun i : Fin 2 => a (Fin.natAdd 6 i))
  rw [show (∑ i : Fin 6,(Finset.Ioi i).card) = 15 by decide] at h6
  rw [show (∑ i : Fin 2,(Finset.Ioi i).card) = 1 by decide] at h2
  change (X - 1 : ℤ[X])^(15+1) ∣ _
  rw [pow_add]
  exact dvd_trans (mul_dvd_mul h6 h2) (bank_factor X a b)

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
