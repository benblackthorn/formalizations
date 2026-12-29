module

public import BHT1TensorStatement

public import BHC5BalanceTensor
public import BHC5RationalRows
public import BHC5OrdinaryTrace
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Star.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Defs

public section

/- The second matrix is entrywise conjugate, not adjoint. Every power
   below uses the same residue unit on every labelled coordinate. -/
namespace Butson.TensorScale.Literal

open Butson.SheetMeasure
open Cyclo (twist)
open Moments (tensor)
open Physical (Balanced balanced_pair balanced_tensor)
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {q : ℕ} [NeZero q]

export BHT1TensorStatement (pair)

omit [Fintype I] [DecidableEq I] in
theorem one_twist {H : Matrix I I ℂ} (ht : ∀ i j, H i j ^ q = 1) :
    twist H (1 : (ZMod q)ˣ) = H := by
  apply Matrix.ext
  intro i j
  change H i j ^ (1 : ZMod q).val = H i j
  by_cases e : q = 1
  · have b := ht i j
    rw [e,pow_one] at b
    rw [b,one_pow]
  have pos : q ≠ 0 := NeZero.ne q
  let : Fact (1 < q) := ⟨by omega⟩
  rw [ZMod.val_one,pow_one]

omit [Fintype I] [DecidableEq I] [NeZero q] in
theorem pair_roots {H : Matrix I I ℂ} (ht : ∀ i j, H i j ^ q = 1)
    (i j : I × I) : pair H i j ^ q = 1 := by
  change (H i.1 j.1 * conj (H i.2 j.2)) ^ q = 1
  rw [mul_pow,← map_pow,ht,ht,map_one,mul_one]

omit [NeZero q] in
theorem tower_roots {H : Matrix I I ℂ} (ht : ∀ i j, H i j ^ q = 1)
    (r : ℕ) (i j : Fin r → I) : tensor r H i j ^ q = 1 := by
  change (∏ k, H (i k) (j k)) ^ q = 1
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun k _ => ht (i k) (j k)

omit [Fintype I] [DecidableEq I] [NeZero q] in
theorem twist_pair (H : Matrix I I ℂ) (u : (ZMod q)ˣ) :
    twist (pair H) u = pair (twist H u) := by
  apply Matrix.ext
  intro i j
  change (H i.1 j.1 * conj (H i.2 j.2)) ^ (u : ZMod q).val =
    H i.1 j.1 ^ (u : ZMod q).val * conj (H i.2 j.2 ^ (u : ZMod q).val)
  rw [mul_pow,map_pow]

omit [NeZero q] in
theorem twist_tower (H : Matrix I I ℂ) (u : (ZMod q)ˣ) (r : ℕ) :
    twist (tensor r H) u = tensor r (twist H u) := by
  apply Matrix.ext
  intro i j
  change (∏ k, H (i k) (j k)) ^ (u : ZMod q).val =
    ∏ k, H (i k) (j k) ^ (u : ZMod q).val
  rw [Finset.prod_pow]

theorem pair_balanced {H : Matrix I I ℂ} (h : Balanced H) : Balanced (pair H) := by
  let B : Matrix I I ℂ := Matrix.of fun i j => conj (H i j)
  have turn (a b : ℂ) : conj a * conj (conj b) = b * conj a := by
    rw [starRingEnd_self_apply,mul_comm]
  have rev (i k : I) : (if k = i then (Fintype.card I : ℂ) else 0) =
      if i = k then (Fintype.card I : ℂ) else 0 := by
    by_cases e : i = k
    · subst k; rfl
    rw [ite_eq_right (Ne.symm e),ite_eq_right e]
  have hb : Balanced B := by
    constructor
    · intro i j
      exact (turn (H i j) (H i j)).trans (h.flat i j)
    · intro i k
      exact (Finset.sum_congr rfl (fun j _ => turn (H i j) (H k j))).trans
        ((h.rows k i).trans (rev i k))
    · intro i k
      exact (Finset.sum_congr rfl (fun j _ => turn (H j i) (H j k))).trans
        ((h.cols k i).trans (rev i k))
  exact balanced_pair h hb

end Butson.TensorScale.Literal
