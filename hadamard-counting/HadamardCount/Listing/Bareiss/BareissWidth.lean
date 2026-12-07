/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.ListingElimination
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# Word bounds for determinants

`determinant_bound`, by Leibniz's formula: a determinant of order `k` with entries of
absolute value at most `B` has absolute value at most `k! B^k`. So every minor of `G` of order
at most `m + 2` fits `minorBits m b = (m + 2)(b + m + 2)` bits at `b = gramBits G`, and the
coefficient width `coeffBits` (`determinant_fits_exact`, `input_minor_fits`).
`certification_margin` gives the margin `(m + 1)(2^minorBits + 1)(2^b + 1) ≤ 2^coeffBits`
that the certificate check needs.
-/

public section


noncomputable section
open scoped BigOperators
namespace HadamardCount.Listing.Bareiss
open Matrix Elimination
variable {s : Type*} [Fintype s] [DecidableEq s]
private theorem unit_abs_one (u : ℤˣ) : (u:ℤ).natAbs=1 := by
  have e : (u:ℤ) * (↑(u⁻¹):ℤ) = 1 := u.mul_inv
  rcases Int.eq_one_or_neg_one_of_mul_eq_one e with h|h <;> rw [h] <;> decide

theorem determinant_bound (T : Matrix s s ℤ) (B : ℕ) (entry : ∀ i j, (T i j).natAbs≤B) :
    T.det.natAbs ≤ (Fintype.card s).factorial*B^(Fintype.card s) := by
  classical
  let v (σ : Equiv.Perm s) : ℤ := (Equiv.Perm.sign σ:ℤ) * ∏ i, T (σ i) i
  have eq : T.det = ∑ σ, v σ := by simpa only [v,Int.cast_id] using Matrix.det_apply' T
  have term (σ : Equiv.Perm s) : (v σ).natAbs ≤ B^(Fintype.card s) := by
    dsimp only [v]
    rw [Int.natAbs_mul,unit_abs_one,one_mul]
    change Int.natAbsHom _ ≤ _
    rw [map_prod]
    simpa using (Finset.prod_le_prod (fun i (_ : i ∈ (Finset.univ : Finset s)) => entry (σ i) i))
  rw [eq]
  calc
    _ ≤ ∑ σ, (v σ).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _ : Equiv.Perm s, B^(Fintype.card s) := Finset.sum_le_sum (fun σ _ => term σ)
    _ = _ := by simp [Fintype.card_perm]

/-- Bit width `(m + 2) * (b + m + 2)` bounding minors of order at most `m + 2` from entries
of width `b`. -/
@[expose] def minorBits (m b : ℕ) := (m+2)*(b+m+2)

theorem determinant_fits_exact {m b : ℕ} (T : Matrix s s ℤ) (hk : Fintype.card s ≤ m+2)
    (h : ∀ i j, (T i j).natAbs ≤ 2^b) : T.det.natAbs ≤ 2^(minorBits m b) := by
  let k := Fintype.card s
  have hk2 : k ≤ 2^k := (Nat.lt_two_pow_self (n:=k)).le
  have hAB : k*k+b*k ≤ minorBits m b := by
    have hmul := Nat.mul_le_mul (show k≤m+2 by dsimp [k]; omega)
      (show k+b≤b+m+2 by dsimp [k]; omega)
    unfold minorBits
    nlinarith
  calc
    _ ≤ k.factorial*(2^b)^k := determinant_bound T _ h
    _ ≤ (2^k)^k*(2^b)^k := Nat.mul_le_mul_right _
      (k.factorial_le_pow.trans (Nat.pow_le_pow_left hk2 k))
    _ = 2^(k*k+b*k) := by rw [←pow_mul,←pow_mul,←pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hAB

theorem minorBits_le (m n b : ℕ) : minorBits m b ≤ coeffBits m n b := by
  have h := Nat.mul_le_mul_right (b+m+2) (show m+2≤m+n+2 by omega)
  unfold coeffBits minorBits
  nlinarith

theorem determinant_fits {m n b : ℕ} (T : Matrix s s ℤ) (hk : Fintype.card s ≤ m+2)
    (h : ∀ i j, (T i j).natAbs ≤ 2^b) : T.det.natAbs ≤ 2^(coeffBits m n b) :=
  (determinant_fits_exact T hk h).trans (Nat.pow_le_pow_right (by decide) (minorBits_le ..))

/-- The coefficient width holds the products and the partial dot sums of the certificate
check. -/
theorem certification_margin (m n b : ℕ) :
    (m+1)*(2^(minorBits m b)+1)*(2^b+1) ≤ 2^(coeffBits m n b) := by
  let t := minorBits m b
  have hm : m+1 ≤ 2^(m+1) := (Nat.lt_two_pow_self (n:=m+1)).le
  have ha (v : ℕ) : 2^v+1≤2^(v+1) := by
    rw [pow_succ]; have hp : 1≤2^v := Nat.one_le_pow _ _ (by decide); omega
  have hsum : (m+1)+(t+1)+(b+1) ≤ coeffBits m n b := by
    dsimp [t,minorBits,coeffBits]; nlinarith
  calc
    _ ≤ (2^(m+1)*2^(t+1))*2^(b+1) := Nat.mul_le_mul (Nat.mul_le_mul hm (ha t)) (ha b)
    _ = 2^((m+1)+(t+1)+(b+1)) := by simp only [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hsum

theorem input_entry_fits {m : ℕ} (G : ZMat m m) (i j : Fin m) :
    (G i j).natAbs ≤ 2^(gramBits G) := by
  have h := Nat.le_pow_clog (b:=2) (by decide) (2+maxEntry G)
  exact (Instructions.entry_le G i j).trans ((Nat.le_add_left _ _).trans h)

theorem input_minor_fits {m n : ℕ} (G : ZMat m m) (I J : s → Fin m)
    (hk : Fintype.card s ≤ m+2) :
    (G.submatrix I J).det.natAbs ≤ 2^(coeffBits m n (gramBits G)) :=
  determinant_fits _ hk (fun i j => input_entry_fits G (I i) (J j))

end HadamardCount.Listing.Bareiss
