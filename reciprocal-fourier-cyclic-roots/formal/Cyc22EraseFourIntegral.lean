module

public import Cyc22EraseFourSchur
public import Mathlib.Algebra.Polynomial.AlgebraMap

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

/-- Integer polynomial ring for the translated jet calculation. -/
abbrev P := Polynomial ℤ

/-- Sixth power of the affine wave at the unit index. -/
@[expose] def root (q : ℂ) (w : MapKey) : ℂ := Sound.wave q w 1 ^ 6

/-- Natural representative of two minus twice the chosen field element. -/
@[expose] def left (t : Key) : ℕ := (1 - (2 * fld t - 1)).val
/-- Natural representative of twice the chosen field element. -/
@[expose] def right (t : Key) : ℕ := (1 + (2 * fld t - 1)).val

/-- Difference of monomials with common multiplier in their exponents. -/
@[expose] def leg (m : ℕ) (h v : Key) : P := X ^ (m * h.val) - X ^ (m * v.val)

/-- Sum of paired left and right leg products over the selected indices. -/
@[expose] def liftD (M : Finset Key) (v a h i : Key) : P :=
  ∑ t ∈ M, leg (left t) h v * leg (right t) i a

/-- Three by three minor with a shared corner index. -/
@[expose] def major {R : Type*} [CommRing R] (d : Key → Key → R) (j l b e c : Key) :=
  cubic (d j b) (d j e) (d j c) (d l b) (d l e) (d l c) (d c b) (d c e) (d c c)

/-- Two by two minor after omitting the shared corner. -/
@[expose] def cut {R : Type*} [CommRing R] (d : Key → Key → R) (j l b e : Key) :=
  minorTwo (d j b) (d j e) (d l b) (d l e)

variable {q : ℂ}

theorem primitive (hq : IsPrimitiveRoot q 22) (w : MapKey) : IsPrimitiveRoot (root q w) 11 :=
  (wave_order hq w).pow_of_coprime 6 (by decide)

theorem evaluate (hq : IsPrimitiveRoot q 22) (w : MapKey) (m : ℕ) (h : Key) :
    aeval (root q w) (X ^ (m * h.val) : P) = Sound.wave q w (6 * (m : F) * fld h) := by
  have lab : ∀ x : Key, (x.val : F) = fld x := by decide
  rw [map_pow, aeval_X, root, ← pow_mul, wave_pow hq, Nat.cast_mul, Nat.cast_mul, lab,
    ← mul_assoc, show ((6 : ℕ) : F) = 6 by decide]

theorem anchor (hq : IsPrimitiveRoot q 22) (w : MapKey) (c : Key) :
    aeval (root q w) (X ^ (2 * c.val) : P) = Sound.wave q w (fld c) := by
  rw [evaluate hq, show (6 : F) * ((2 : ℕ) : F) = 1 by decide, one_mul]

theorem value (hq : IsPrimitiveRoot q 22) (w : MapKey) (M : Finset Key) (v a h i : Key) :
    aeval (root q w) (liftD M v a h i) = edge q w M v a h i := by
  have rl : ∀ t : Key, (6 : F) * (left t : F) = 1 - fld t := by decide
  have rr : ∀ t : Key, (6 : F) * (right t : F) = fld t := by decide
  rw [liftD, map_sum, edge]
  unfold Schur.phase
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  simp only [leg, map_mul, map_sub, evaluate hq, rl, rr, wave_add hq]
  ring

/-- This is the signed corner identity of the original ordered cell,
not a test in a residue field. -/
theorem lift_board (hq : IsPrimitiveRoot q 22) {w : MapKey} {M : Finset Key}
    {p : LayerPair} {c a b d v j l : Key} (data : Board q w M p c a b d v j l) :
    2 * aeval (root q w) (major (liftD M v a) j l b d c) =
      11 * aeval (root q w) (X^(2*c.val) : P) *
        aeval (root q w) (cut (liftD M v a) j l b d) := by
  simp only [major, cut, cubic, minorTwo, map_add, map_sub, map_mul, value hq, anchor hq]
  exact data.determinant

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
