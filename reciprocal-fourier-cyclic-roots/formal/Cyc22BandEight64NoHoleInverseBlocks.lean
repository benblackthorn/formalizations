module

public import Mathlib.LinearAlgebra.Vandermonde
public import Cyc22BandEight64NoHoleMonicBlocks
public import Cyc22PrimeInterpolation
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

local notation "F₁₁" => ZMod 11

variable {n : ℕ}

theorem remainder_below (x : Fin n → F₁₁) (k : ℕ) (r : Fin n) (hk : k < r.val) :
    remainder x k r = 0 := by
  have lt : (X^k : F₁₁[X]).degree < (nodes x).degree := by
    rw [degree_X_pow,nodes_degree]
    exact WithBot.coe_lt_coe.mpr (hk.trans r.isLt)
  rw [remainder,(modByMonic_eq_self_iff (nodes_monic x)).mpr lt,
    coeff_X_pow,ite_eq_right (ne_of_gt hk)]

/-- Here the Vandermonde has *constant* nodes in the residue field,
not the integral polynomial nodes that extracted the first 16 powers. -/
@[expose] def liftColumn (x : Fin n → F₁₁) (P : Fin n → F₁₁[X]) (r : Fin n) :
    F₁₁[X] :=
  ∑ i, C ((Matrix.vandermonde x)⁻¹ r i) * P i

theorem liftColumn_coeff (x : Fin n → F₁₁) (inj : Function.Injective x)
    (P : Fin n → F₁₁[X]) (r : Fin n) (k : ℕ) (c : F₁₁)
    (h : ∀ i, (P i).coeff k = x i ^ k * c) :
    (liftColumn x P r).coeff k = remainder x k r * c := by
  let W := Matrix.vandermonde x
  have hw : IsUnit W.det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr inj)
  have eval : W.mulVec (remainder x k) = (fun i => x i ^ k) := by
    funext i
    exact interpolate x k i
  have inv : (W⁻¹).mulVec (fun i => x i ^ k) = remainder x k := by
    rw [← eval,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul W hw,Matrix.one_mulVec]
  have row : (∑ i, (Matrix.vandermonde x)⁻¹ r i * x i ^ k) = remainder x k r :=
    congrFun inv r
  rw [liftColumn,finsetSum_coeff]
  simp only [coeff_C_mul,h,← mul_assoc,← Finset.sum_mul,row]

/-- First six coordinates of the eight-site row vector. -/
@[expose] def firstSix (x : Fin 8 → F₁₁) (i : Fin 6) : F₁₁ := x (i.castAdd 2)
/-- Final two coordinates of the eight-site row vector. -/
@[expose] def lastTwo (x : Fin 8 → F₁₁) (i : Fin 2) : F₁₁ := x (Fin.natAdd 6 i)

/-- Inverse row transformation split into blocks of six and two. -/
@[expose] def inverseRows (x : Fin 8 → F₁₁) (B : Matrix (Fin 8) (Fin 8) F₁₁[X]) :
    Matrix (Fin 8) (Fin 8) F₁₁[X] :=
  fun i j => Fin.addCases
    (liftColumn (firstSix x) (fun l => B (l.castAdd 2) j))
    (liftColumn (lastTwo x) (fun l => B (Fin.natAdd 6 l) j)) i

theorem inverseRows_long (x : Fin 8 → F₁₁) (B : Matrix (Fin 8) (Fin 8) F₁₁[X])
    (r : Fin 6) (j : Fin 8) :
    inverseRows x B (r.castAdd 2) j =
      liftColumn (firstSix x) (fun l => B (l.castAdd 2) j) r := by
  rw [inverseRows,Fin.addCases_left]

theorem inverseRows_short (x : Fin 8 → F₁₁) (B : Matrix (Fin 8) (Fin 8) F₁₁[X])
    (r : Fin 2) (j : Fin 8) :
    inverseRows x B (Fin.natAdd 6 r) j =
      liftColumn (lastTwo x) (fun l => B (Fin.natAdd 6 l) j) r := by
  rw [inverseRows,Fin.addCases_right]

/-- Only multiplication by a block matrix is needed for divisibility.
Invertibility is used in the row readback, never assumed across blocks. -/
theorem inverseRows_order (x : Fin 8 → F₁₁) (B : Matrix (Fin 8) (Fin 8) F₁₁[X])
    (ord : X^26 ∣ B.det) : X^26 ∣ (inverseRows x B).det := by
  let f : F₁₁ →+* F₁₁[X] := C
  have formula := six_two_det (inverseRows x B) B
    (f.mapMatrix ((Matrix.vandermonde (firstSix x))⁻¹))
    (f.mapMatrix ((Matrix.vandermonde (lastTwo x))⁻¹))
    (fun i j => inverseRows_long x B i j)
    (fun i j => inverseRows_short x B i j)
  rw [formula]
  exact dvd_mul_of_dvd_right ord _

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
