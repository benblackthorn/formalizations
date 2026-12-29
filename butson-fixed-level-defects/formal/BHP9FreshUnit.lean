module

public import BHP9FreshLetter

public section

namespace BHP9.Fresh.Scan
open Orbit
open Butson.TensorScale.Literal.Bridge (letters)
open scoped Matrix ComplexConjugate

/-- Four representative rows of the scalar matrix `36I`. -/
def unitBank : Bank := fun i q => diag 36 (rep i) q

private theorem unit_cells00 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 0) (0,j) = unitBank 0 (0,j) := by
  fin_cases j <;> decide

private theorem unit_cells01 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 0) (1,j) = unitBank 0 (1,j) := by
  fin_cases j <;> decide

private theorem unit_cells02 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 0) (2,j) = unitBank 0 (2,j) := by
  fin_cases j <;> decide

private theorem unit_cells03 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 0) (3,j) = unitBank 0 (3,j) := by
  fin_cases j <;> decide

private theorem unit_cells04 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 0) (4,j) = unitBank 0 (4,j) := by
  fin_cases j <;> decide

private theorem unit_cells05 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 0) (5,j) = unitBank 0 (5,j) := by
  fin_cases j <;> decide

private theorem unit_cells10 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 1) (0,j) = unitBank 1 (0,j) := by
  fin_cases j <;> decide

private theorem unit_cells11 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 1) (1,j) = unitBank 1 (1,j) := by
  fin_cases j <;> decide

private theorem unit_cells12 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 1) (2,j) = unitBank 1 (2,j) := by
  fin_cases j <;> decide

private theorem unit_cells13 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 1) (3,j) = unitBank 1 (3,j) := by
  fin_cases j <;> decide

private theorem unit_cells14 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 1) (4,j) = unitBank 1 (4,j) := by
  fin_cases j <;> decide

private theorem unit_cells15 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 1) (5,j) = unitBank 1 (5,j) := by
  fin_cases j <;> decide

private theorem unit_cells20 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 2) (0,j) = unitBank 2 (0,j) := by
  fin_cases j <;> decide

private theorem unit_cells21 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 2) (1,j) = unitBank 2 (1,j) := by
  fin_cases j <;> decide

private theorem unit_cells22 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 2) (2,j) = unitBank 2 (2,j) := by
  fin_cases j <;> decide

private theorem unit_cells23 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 2) (3,j) = unitBank 2 (3,j) := by
  fin_cases j <;> decide

private theorem unit_cells24 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 2) (4,j) = unitBank 2 (4,j) := by
  fin_cases j <;> decide

private theorem unit_cells25 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 2) (5,j) = unitBank 2 (5,j) := by
  fin_cases j <;> decide

private theorem unit_cells30 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 3) (0,j) = unitBank 3 (0,j) := by
  fin_cases j <;> decide

private theorem unit_cells31 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 3) (1,j) = unitBank 3 (1,j) := by
  fin_cases j <;> decide

private theorem unit_cells32 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 3) (2,j) = unitBank 3 (2,j) := by
  fin_cases j <;> decide

private theorem unit_cells33 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 3) (3,j) = unitBank 3 (3,j) := by
  fin_cases j <;> decide

private theorem unit_cells34 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 3) (4,j) = unitBank 3 (4,j) := by
  fin_cases j <;> decide

private theorem unit_cells35 (j : Site) :
    dot (starTable (gen 1)) (gen 1) (rep 3) (5,j) = unitBank 3 (5,j) := by
  fin_cases j <;> decide

theorem unit_cells : Cells (starTable (gen 1)) (gen 1) unitBank := by
  rintro a ⟨i,j⟩
  fin_cases a <;> fin_cases i
  · exact unit_cells00 j
  · exact unit_cells01 j
  · exact unit_cells02 j
  · exact unit_cells03 j
  · exact unit_cells04 j
  · exact unit_cells05 j
  · exact unit_cells10 j
  · exact unit_cells11 j
  · exact unit_cells12 j
  · exact unit_cells13 j
  · exact unit_cells14 j
  · exact unit_cells15 j
  · exact unit_cells20 j
  · exact unit_cells21 j
  · exact unit_cells22 j
  · exact unit_cells23 j
  · exact unit_cells24 j
  · exact unit_cells25 j
  · exact unit_cells30 j
  · exact unit_cells31 j
  · exact unit_cells32 j
  · exact unit_cells33 j
  · exact unit_cells34 j
  · exact unit_cells35 j

theorem directed (k : K) :
    (view k (gen 1))ᴴ * view k (gen 1) = (36:ℂ) • (1:Mat) := by
  have a : stable (view k (starTable (gen 1))) := by
    rw [view_star]
    exact stable_adj (stable_gen k 1)
  have b : stable (view k (diag 36)) := by
    rw [view_diag]
    exact stable_smul _ stable_one
  have c : view k (expand unitBank) = view k (diag 36) :=
    readback k unitBank (view k (diag 36)) b (fun _ _ => rfl)
  rw [product k a (stable_gen k 1) unit_cells, view_star, view_diag] at c
  norm_num at c
  exact c

theorem units (u : (ZMod 12)ˣ) :
    ∃ k : K, ((power k * 1 : ℕ) : ZMod 12) = (u:ZMod 12) := by
  have h : ∀ a b : ZMod 12, a*b=1 → a=1 ∨ a=5 ∨ a=7 ∨ a=11 := by decide
  rcases h u.val u.inv u.val_inv with hu | hu | hu | hu
  · exact ⟨0, by rw [show (u:ZMod 12) = 1 from hu]; decide⟩
  · exact ⟨1, by rw [show (u:ZMod 12) = 5 from hu]; decide⟩
  · exact ⟨2, by rw [show (u:ZMod 12) = 7 from hu]; decide⟩
  · exact ⟨3, by rw [show (u:ZMod 12) = 11 from hu]; decide⟩

/-- The adjoint is a left inverse, so the columns are orthonormal. -/
@[expose] def LeftUnit (X : Mat) : Prop := Xᴴ * X = 1

theorem letter_left (u : (ZMod 12)ˣ) : LeftUnit (letters 12 H u) := by
  obtain ⟨k,hk⟩ := units u
  have a := directed k
  rw [oriented k 1 u hk, D, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofNat, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show (6:ℂ)*6=36 by norm_num] at a
  have h := congrArg (fun M : Mat => (36:ℂ)⁻¹ • M) a
  simpa only [LeftUnit, smul_smul, inv_mul_cancel₀ (show (36:ℂ) ≠ 0 by norm_num),
    one_smul] using h

theorem left_product {X Y : Mat} (hx : LeftUnit X) (hy : LeftUnit Y) :
    LeftUnit (X*Y) := by
  unfold LeftUnit at *
  rw [Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc Xᴴ,
    hx, one_mul, hy]

theorem left_four {X : Mat} (h : LeftUnit X) : LeftUnit (X^4) := by
  have h2 : LeftUnit (X^2) := by rw [pow_two]; exact left_product h h
  rw [show X^4 = X^2 * X^2 by rw [← pow_add]]
  exact left_product h2 h2

theorem inverse_read {X Y : Mat} (h : LeftUnit X) (right : X * Y = 1) : Y = Xᴴ := by
  unfold LeftUnit at h
  calc
    Y = (Xᴴ * X) * Y := by rw [h, one_mul]
    _ = Xᴴ := by rw [mul_assoc, right, mul_one]

end BHP9.Fresh.Scan
