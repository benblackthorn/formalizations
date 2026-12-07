/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Meter.SizePolynomial
public import HadamardCount.Listing.Meter.MeterWidth

/-!
# Polynomials and the bit lengths of principal submatrices

`Polynomial3.mono` shows that a polynomial with natural coefficients is monotone in each
variable, and `Polynomial3.subst` that substituting polynomials into one gives a
polynomial. A principal submatrix of `G` has no larger entry and no larger bit length than
`G` (`minor_maxEntry`, `minor_gramBits`), and an entry bound at most `maxEntry G` has bit
length at most `gramBits G` (`minor_boundBits`).
-/

public section

namespace HadamardCount.Listing

theorem Polynomial3.mono {p : ℕ → ℕ → ℕ → ℕ} (hp : Polynomial3 p) {a b c A B C : ℕ}
    (ha : a≤A) (hb : b≤B) (hc : c≤C) : p a b c ≤ p A B C := by
  induction hp with
  | first => exact ha
  | second => exact hb
  | third => exact hc
  | const _ => exact le_rfl
  | add _ _ h k => exact Nat.add_le_add h k
  | mul _ _ h k => exact Nat.mul_le_mul h k
  | pow n _ h => exact Nat.pow_le_pow_left h n

theorem Polynomial3.subst {p f g h : ℕ → ℕ → ℕ → ℕ} (hp : Polynomial3 p)
    (hf : Polynomial3 f) (hg : Polynomial3 g) (hh : Polynomial3 h) :
    Polynomial3 (fun a b c => p (f a b c) (g a b c) (h a b c)) := by
  induction hp with
  | first => exact hf
  | second => exact hg
  | third => exact hh
  | const n => exact Polynomial3.const n
  | add _ _ F G => exact F.add G
  | mul _ _ F G => exact F.mul G
  | pow n _ F => exact F.pow n

open Instructions

theorem minor_maxEntry {r m : ℕ} (G : ZMat m m) (e : Fin r → Fin m) :
    maxEntry (G.submatrix e e) ≤ maxEntry G := by
  apply Finset.sup_le; intro i _
  apply Finset.sup_le; intro j _
  exact entry_le G (e i) (e j)

theorem minor_gramBits {r m : ℕ} (G : ZMat m m) (e : Fin r → Fin m) :
    gramBits (G.submatrix e e) ≤ gramBits G :=
  Nat.clog_mono_right 2 (Nat.add_le_add_left (minor_maxEntry G e) 2)

theorem minor_boundBits {m E : ℕ} (G : ZMat m m) (h : E ≤ maxEntry G) :
    boundBits (some E) ≤ gramBits G := Nat.clog_mono_right 2 (Nat.add_le_add_left h 2)

end HadamardCount.Listing
