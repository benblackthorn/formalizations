module

public import Cyc22BandEight64FullSignedBank
public import Cyc22BandEight64NoHoleMonicBlocks

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open Polynomial
open scoped BigOperators
open NoHole64

noncomputable section

/-- Both index sets are reindexed by the very same sum equivalence;
the final determinant has no permutation sign. Neither cross block
is a restriction on the source matrix. -/
theorem five_three_det {R : Type*} [CommRing R]
    (A M : Matrix (Fin 8) (Fin 8) R)
    (P : Matrix (Fin 5) (Fin 5) R) (Q : Matrix (Fin 3) (Fin 3) R)
    (first : ∀ i : Fin 5, ∀ j : Fin 8,
      A (i.castAdd 3) j = ∑ r : Fin 5, P i r * M (r.castAdd 3) j)
    (last : ∀ i : Fin 3, ∀ j : Fin 8,
      A (Fin.natAdd 5 i) j = ∑ r : Fin 3, Q i r * M (Fin.natAdd 5 r) j) :
    A.det = P.det * Q.det * M.det := by
  let e : Fin 5 ⊕ Fin 3 ≃ Fin 8 := finSumFinEquiv
  have fac : A.submatrix e e = Matrix.fromBlocks P 0 0 Q * M.submatrix e e := by
    apply Matrix.ext
    rintro (i | i) j
    · rw [Matrix.mul_apply,Fintype.sum_sum_type]
      simp only [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,
        Matrix.submatrix_apply]
      exact first i (e j)
    · rw [Matrix.mul_apply,Fintype.sum_sum_type]
      simp only [Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,
        Matrix.submatrix_apply]
      exact last i (e j)
  have h := congrArg Matrix.det fac
  rwa [Matrix.det_submatrix_equiv_self,Matrix.det_mul,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_submatrix_equiv_self] at h

/-- The sign depends on the physical column slot. Equal keys in
opposite layers retain opposite signs on all three short rows. -/
@[expose] def bank {R : Type*} [CommRing R] (t : R)
    (a b : Fin 8 → ℕ) : Matrix (Fin 8) (Fin 8) R :=
  fun i j => if i.val < 5 ∨ j.val < 4 then t^(a i*b j) else -(t^(a i*b j))

theorem bank_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (t : R) (a b : Fin 8 → ℕ) :
    f.mapMatrix (bank t a b) = bank (f t) a b := by
  apply Matrix.ext
  intro i j
  change f (bank t a b i j) = _
  by_cases h : i.val < 5 ∨ j.val < 4 <;> simp [bank,h]

/-- Over the integer polynomial ring the determinant is divisible
by both within-block Vandermonde determinants. This is an exact
factorization before any specialization. -/
theorem bank_factor {R : Type*} [CommRing R] [Nontrivial R]
    (t : R) (a b : Fin 8 → ℕ) :
    (Matrix.vandermonde (fun i : Fin 5 => t^(a (i.castAdd 3)))).det *
      (Matrix.vandermonde (fun i : Fin 3 => t^(a (Fin.natAdd 5 i)))).det ∣
      (bank t a b).det := by
  let u : Fin 5 → R := fun i => t^(a (i.castAdd 3))
  let v : Fin 3 → R := fun i => t^(a (Fin.natAdd 5 i))
  let M : Matrix (Fin 8) (Fin 8) R := fun i j =>
    Fin.addCases (fun l : Fin 5 => remainder u (b j) l)
      (fun l : Fin 3 => if j.val < 4 then remainder v (b j) l else -remainder v (b j) l) i
  refine ⟨M.det,five_three_det (bank t a b) M
    (Matrix.vandermonde u) (Matrix.vandermonde v) ?_ ?_⟩
  · intro i j
    have low : (i.castAdd 3).val < 5 := i.isLt
    have h : (i.castAdd 3).val < 5 ∨ j.val < 4 := Or.inl low
    simp only [bank,ite_eq_left h,M,Fin.addCases_left,Matrix.vandermonde_apply]
    rw [interpolate,pow_mul]
  · intro i j
    have high : ¬ (Fin.natAdd 5 i).val < 5 :=
      Nat.not_lt.mpr (Nat.le_add_right 5 i.val)
    by_cases hj : j.val < 4
    · have h : (Fin.natAdd 5 i).val < 5 ∨ j.val < 4 := Or.inr hj
      simp only [bank,ite_eq_left h,M,Fin.addCases_right,
        ite_eq_left hj,Matrix.vandermonde_apply]
      rw [interpolate,pow_mul]
    · have h := not_or.mpr ⟨high,hj⟩
      simp only [bank,ite_eq_right h,M,Fin.addCases_right,ite_eq_right hj,
        Matrix.vandermonde_apply,mul_neg,Finset.sum_neg_distrib]
      rw [interpolate,pow_mul]

export NoHole64.FullSigned
  (vander_order)

/-- Ten long and three short factors. There is no distinctness
assumption across the blocks, where the same key may repeat. -/
theorem bank_order13 (a b : Fin 8 → ℕ) :
    (X - 1 : ℤ[X])^13 ∣ (bank X a b).det := by
  have h5 := vander_order (fun i : Fin 5 => a (i.castAdd 3))
  have h3 := vander_order (fun i : Fin 3 => a (Fin.natAdd 5 i))
  rw [show (∑ i : Fin 5,(Finset.Ioi i).card) = 10 by decide] at h5
  rw [show (∑ i : Fin 3,(Finset.Ioi i).card) = 3 by decide] at h3
  change (X - 1 : ℤ[X])^(10+3) ∣ _
  rw [pow_add]
  exact dvd_trans (mul_dvd_mul h5 h3) (bank_factor X a b)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
