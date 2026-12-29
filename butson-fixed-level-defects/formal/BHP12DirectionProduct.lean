module

public import BHC5ClockPower

public import BHC5FourierLetter
public import Mathlib.RingTheory.RootsOfUnity.Complex

public section

/- The forward implication uses two maps from new indices to old indices.
   The columns have order (x,k). This gives no classification. -/
noncomputable section

namespace Butson.DirectionLaw
open Butson.FourierLetter

/-- Two residues indexing a physical site of the block matrix. -/
abbrev Axis (q : ℕ) := Butson.SheetMeasure.Partial.Sites q
/-- One permutation of the residue ring as a set for each block index. -/
abbrev Family (q : ℕ) := ZMod q → Equiv.Perm (ZMod q)

variable {q : ℕ}

/-- Bilinear phase exponent with the first row coordinate permuted by the column block. -/
@[expose] def expo (π : Family q) (i j : Axis q) : ZMod q :=
  i.2 * j.2 + j.1 * π j.2 i.1

/-- Permute the first row index and scale the second by the inverse block multiplier. -/
def row (σ : Equiv.Perm (ZMod q)) (A : (ZMod q)ˣ) : Equiv.Perm (Axis q) where
  toFun i := (σ i.1, A.inv * i.2)
  invFun i := (σ.symm i.1, A.val * i.2)
  left_inv i := by
    change (σ.symm (σ i.1), A.val * (A.inv * i.2)) = i
    rw [Equiv.symm_apply_apply, ← mul_assoc, A.val_inv, one_mul]
  right_inv i := by
    change (σ (σ.symm i.1), A.inv * (A.val * i.2)) = i
    rw [Equiv.apply_symm_apply, ← mul_assoc, A.inv_val, one_mul]

/-- Affine permutation of block labels with unit multiplier. -/
@[expose] def fibre (A : (ZMod q)ˣ) (B : ZMod q) : Equiv.Perm (ZMod q) where
  toFun k := A.val * k + B
  invFun l := A.inv * (l - B)
  left_inv k := by
    change A.inv * (A.val * k + B - B) = k
    rw [add_sub_cancel_right, ← mul_assoc, A.inv_val, one_mul]
  right_inv l := by
    change A.val * (A.inv * (l - B)) + B = l
    rw [← mul_assoc, A.val_inv, one_mul, sub_add_cancel]

/-- Relabel column blocks affinely and rescale the inner coordinate separately in each block. -/
def col (A : (ZMod q)ˣ) (B : ZMod q) (c : ZMod q → (ZMod q)ˣ) :
    Equiv.Perm (Axis q) where
  toFun j := ((c j.2).val * j.1, fibre A B j.2)
  invFun j := ((c ((fibre A B).symm j.2)).inv * j.1, (fibre A B).symm j.2)
  left_inv j := by
    change ((c ((fibre A B).symm (fibre A B j.2))).inv * ((c j.2).val * j.1),
      (fibre A B).symm (fibre A B j.2)) = j
    rw [Equiv.symm_apply_apply, ← mul_assoc, (c j.2).inv_val, one_mul]
  right_inv j := by
    change ((c ((fibre A B).symm j.2)).val * ((c ((fibre A B).symm j.2)).inv * j.1),
      fibre A B ((fibre A B).symm j.2)) = j
    rw [Equiv.apply_symm_apply, ← mul_assoc, (c ((fibre A B).symm j.2)).val_inv, one_mul]

variable (π τ : Family q) (σ : Equiv.Perm (ZMod q)) (A : (ZMod q)ˣ) (B : ZMod q)
  (c : ZMod q → (ZMod q)ˣ) (b : ZMod q → ZMod q)

theorem expo_map
    (h : ∀ k s, τ k s = (c k).val * π (A.val * k + B) (σ s) + b k)
    (i j : Axis q) :
    expo τ i j = -(A.inv * i.2 * B) + b j.2 * j.1 +
      expo π (row σ A i) (col A B c j) := by
  have cancel : A.inv * i.2 * (A.val * j.2) = i.2 * j.2 := by
    rw [mul_assoc, mul_left_comm i.2 A.val j.2, ← mul_assoc, A.inv_val, one_mul]
  change i.2 * j.2 + j.1 * τ j.2 i.1 = -(A.inv * i.2 * B) + b j.2 * j.1 +
    (A.inv * i.2 * (A.val * j.2 + B) + (c j.2).val * j.1 * π (A.val * j.2 + B) (σ i.1))
  rw [h j.2 i.1, mul_add (A.inv * i.2), cancel]
  ring

/-- Complex root of unity with positive argument `2π/n`. -/
@[expose] def positive (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))

theorem positive_primitive (n : ℕ) [NeZero n] : IsPrimitiveRoot (positive n) n :=
  Complex.isPrimitiveRoot_exp n (NeZero.ne n)

variable [NeZero q] {ξ : ℂ}

/-- Block matrix obtained by evaluating the permuted exponent at a chosen root. -/
@[expose] def seed (ξ : ℂ) (f : Family q) : Matrix (Axis q) (Axis q) ℂ :=
  Matrix.of fun i j => tone ξ (expo f i j)

omit [NeZero q] in
theorem phase_order (hz : IsPrimitiveRoot ξ q) (x : ZMod q) : tone ξ x ^ q = 1 := by
  change (ξ ^ x.val) ^ q = 1
  rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]

theorem product_map (hz : IsPrimitiveRoot ξ q)
    (h : ∀ k s, τ k s = (c k).val * π (A.val * k + B) (σ s) + b k)
    (i j : Axis q) :
    seed ξ τ i j = tone ξ (-(A.inv * i.2 * B)) * tone ξ (b j.2 * j.1) *
      seed ξ π (row σ A i) (col A B c j) := by
  simp only [seed, Matrix.of_apply]
  rw [expo_map π τ σ A B c b h i j, tone_add hz, tone_add hz]

end Butson.DirectionLaw
