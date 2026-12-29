module

public import BHP7Corners

public import BHP8Octic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.BigOperators.Fin

public section

/- Rational matrices with a shared positive denominator on the
   original pair of six-valued indices. No field computations in data. -/
namespace Butson.EightMoment.Exact
open scoped ComplexConjugate

/-- A row and a column of the order-six seed, indexing one physical phase. -/
abbrev Site := Butson.EightGap.Spin.Cell

/-- Exact sum of six eighth-root expressions. -/
@[expose] def six (f : Fin 6 → Quad) : Quad :=
  plus (f 0) (plus (f 1) (plus (f 2) (plus (f 3) (plus (f 4) (f 5)))))

/-- Sum over all 36 cells of the seed, by rows and then by columns. -/
@[expose] def total (f : Site → Quad) : Quad := six fun i => six fun j => f (i,j)

theorem ev_six (z : ℂ) (f : Fin 6 → Quad) :
    ev z (six f) = ∑ i, ev z (f i) := by
  simp [six,ev_plus,Fin.sum_univ_succ]

theorem ev_total (z : ℂ) (f : Site → Quad) :
    ev z (total f) = ∑ i, ev z (f i) := by
  rw [Fintype.sum_prod_type]
  simp only [total,ev_six]

/-- Exact matrix on the 36 phase coordinates with a common positive denominator. -/
structure Sheet where
  /-- Common natural denominator of all entries. -/
  den : ℕ
  /-- The common denominator cannot vanish. -/
  nz : den ≠ 0
  /-- Matrix of numerators in the power basis of the eighth root. -/
  num : Site → Site → Quad

/-- Trace numerator with the common denominator left out. -/
@[expose] def diag (A : Sheet) : Quad := total fun i => A.num i i

/-- Matrix multiplication using the product of the two common denominators. -/
@[expose] def product (A B : Sheet) : Sheet where
  den := A.den * B.den
  nz := mul_ne_zero A.nz B.nz
  num i j := total fun k => times (A.num i k) (B.num k j)

/-- Conjugate transpose in the eighth-root coefficient representation. -/
@[expose] def adj (A : Sheet) : Sheet where
  den := A.den
  nz := A.nz
  num i j := flip (A.num j i)

/-- Scale by a rational with integer numerator and nonzero natural denominator. -/
@[expose] def rational (m : ℤ) (n : ℕ) (hn : n ≠ 0) (A : Sheet) : Sheet where
  den := n * A.den
  nz := mul_ne_zero hn A.nz
  num i j := byInt m (A.num i j)

/-- Matrix addition by cross-multiplying the two common denominators. -/
@[expose] def combine (A B : Sheet) : Sheet where
  den := A.den * B.den
  nz := mul_ne_zero A.nz B.nz
  num i j := plus (byInt (B.den : ℤ) (A.num i j)) (byInt (A.den : ℤ) (B.num i j))

/-- Identity on the 36 phase coordinates with denominator one. -/
@[expose] def unitSheet : Sheet :=
  ⟨1,one_ne_zero,fun i j => if i = j then whole 1 else whole 0⟩

/-- Zero matrix with the same denominator-one convention. -/
@[expose] def nullSheet : Sheet := ⟨1,one_ne_zero,fun _ _ => whole 0⟩

/-- Evaluate the numerator polynomials and divide by the common denominator. -/
@[expose] noncomputable def unpack (z : ℂ) (A : Sheet) : Matrix Site Site ℂ :=
  Matrix.of fun i j => ev z (A.num i j) / (A.den : ℂ)

theorem den_ne (A : Sheet) : (A.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr A.nz

theorem unpack_unit (z : ℂ) : unpack z unitSheet = 1 := by
  apply Matrix.ext
  intro i j
  by_cases e : i = j <;> simp [unpack,unitSheet,e,ev_whole,Matrix.one_apply]

theorem unpack_null (z : ℂ) : unpack z nullSheet = 0 := by
  apply Matrix.ext
  intro i j
  simp [unpack,nullSheet,ev_whole]

theorem unpack_rat (z : ℂ) (m : ℤ) (n : ℕ) (hn : n ≠ 0) (A : Sheet) :
    unpack z (rational m n hn A) = ((m : ℂ)/(n : ℂ)) • unpack z A := by
  apply Matrix.ext
  intro i j
  change ev z (byInt m (A.num i j)) / ((n*A.den : ℕ) : ℂ) =
    ((m : ℂ)/(n : ℂ)) * (ev z (A.num i j)/(A.den : ℂ))
  rw [ev_byInt,Nat.cast_mul,div_mul_div_comm]

theorem unpack_combine (z : ℂ) (A B : Sheet) :
    unpack z (combine A B) = unpack z A + unpack z B := by
  apply Matrix.ext
  intro i j
  simp only [unpack,combine,Matrix.of_apply,Matrix.add_apply,ev_plus,
    ev_byInt,Int.cast_natCast,Nat.cast_mul]
  apply (div_eq_iff (mul_ne_zero (den_ne A) (den_ne B))).mpr
  rw [add_mul]
  let x := ev z (A.num i j)
  let y := ev z (B.num i j)
  let a : ℂ := A.den
  let b : ℂ := B.den
  have na : a ≠ 0 := den_ne A
  have nb : b ≠ 0 := den_ne B
  change b*x + a*y = x/a*(a*b) + y/b*(a*b)
  calc
    b*x + a*y = b*(x/a*a) + a*(y/b*b) := by
      rw [div_mul_cancel₀ x na,div_mul_cancel₀ y nb]
    _ = _ := by ring

variable {z : ℂ}

theorem unpack_product (h4 : z^4 = -1) (A B : Sheet) :
    unpack z (product A B) = unpack z A * unpack z B := by
  apply Matrix.ext
  intro i j
  simp only [unpack,product,Matrix.of_apply,Matrix.mul_apply,ev_total,
    ev_times h4,Nat.cast_mul,div_mul_div_comm]
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem unpack_adj (h4 : z^4 = -1) (hu : z * conj z = 1) (A : Sheet) :
    unpack z (adj A) = (unpack z A).conjTranspose := by
  apply Matrix.ext
  intro i j
  change ev z (flip (A.num j i))/(A.den : ℂ) =
    conj (ev z (A.num j i)/(A.den : ℂ))
  rw [ev_flip h4 hu,map_div₀,map_natCast]

theorem unpack_trace (z : ℂ) (A : Sheet) (n : ℕ)
    (ok : diag A = whole ((A.den : ℤ) * (n : ℤ))) :
    (unpack z A).trace = (n : ℂ) := by
  change (∑ i : Site, ev z (A.num i i)/(A.den : ℂ)) = _
  have e := congrArg (ev z) ok
  simp only [diag,ev_total,ev_whole,Int.cast_mul,Int.cast_natCast] at e
  simp only [div_eq_mul_inv,← Finset.sum_mul,e]
  rw [mul_right_comm,mul_inv_cancel₀ (den_ne A),one_mul]

end Butson.EightMoment.Exact
