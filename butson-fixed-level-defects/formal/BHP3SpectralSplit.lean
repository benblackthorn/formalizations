module

public import BHP3SpectralBasis
public import BHP3GaussHalf

public section

/- Simultaneous extraction of the line and the literal 3-by-3 block.
The line is fixed only in the generic case. -/
namespace BHP3Rect.Spectrum
open Gauss Polynomial BHP3CRT.Cubic

variable {K : Type*} [CommRing K]

/-- Choose the generic or special normalized four-dimensional Fourier block. -/
@[expose] def four (s : Bool) (χ : Phase K) (v : F) : Matrix Bits Bits K :=
  if s then specialNormal χ v else normal χ v

/-- Choose the cubic block from the corresponding frequency type. -/
@[expose] def triple (s : Bool) (t : K) : Matrix (Fin 3) (Fin 3) K :=
  if s then specialBlock t else genericBlock t

/-- Scalar remaining after the triple, equal to one or the cube of the phase. -/
@[expose] def spare (s : Bool) (t : K) : K := if s then t^3 else 1

theorem separate (s : Bool) (χ : Phase K) (v : F) (h : K) :
    (h • four s χ v) * encode s = encode s *
      Matrix.fromBlocks (Matrix.diagonal (fun _ : Unit => 2*h*spare s (χ.val v)))
        0 0 (h • triple s (χ.val v)) := by
  apply by_action
  intro w
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, encode_action, encode_action,
    Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    Matrix.smul_mulVec, Matrix.smul_mulVec]
  funext i
  rcases i with ⟨p,q⟩
  cases s <;> cases p <;> cases q <;>
    simp [Pi.smul_apply, smul_eq_mul, row4, mix, four,
      triple, spare, normal, specialNormal, opposite, firstPower, secondPower,
      genericBlock, specialBlock, χ.zero, val_two, val_three, val_four,
      Matrix.vecHead, Matrix.vecTail] <;> ring1

theorem four_poly (s : Bool) (χ : Phase K) (v : F) {h : K} (hh : 2*h = 1) :
    (h • four s χ v).charpoly =
      (X - C (spare s (χ.val v))) * (h • triple s (χ.val v)).charpoly := by
  rw [transported (by decide : Fintype.card Bits = Fintype.card Cell)
      (encode_extract hh s) (extract_encode hh s) (separate s χ v h),
    Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_diagonal, Fintype.prod_unique,
    hh, one_mul]

theorem phase_five (χ : Phase K) (v : F) : (χ.val v)^5 = 1 := by
  rw [show (5 : ℕ) = 4+1 by decide, pow_succ, ← val_four, ← χ.add,
    show v*4 + v = 0 by
      rw [show v*4 + v = v*5 by ring1, show (5 : F) = 0 by decide, mul_zero],
    χ.zero]

-- Actual monic polynomials; a factor h is required with each doubled cubic.
/-- Scaled generic cubic as a polynomial in its eigenvalue variable. -/
@[expose] noncomputable def g (h t : K) : K[X] := C h * generic2 (C t) X
/-- Scaled special cubic as a polynomial in its eigenvalue variable. -/
@[expose] noncomputable def s (h t : K) : K[X] := C h * special2 (C t) X

theorem cubics (χ : Phase K) (v : F) {h : K} (hh : 2*h = 1) :
    (h • normal χ v).charpoly = (X-1) * g h (χ.val v) ∧
    (h • specialNormal χ v).charpoly = (X-C ((χ.val v)^3)) * s h (χ.val v) := by
  have hC : C h * 2 = (1 : K[X]) := by
    rw [mul_comm]
    simpa [map_ofNat] using congrArg (fun r : K => (C r : K[X])) hh
  obtain ⟨hg,hs⟩ := normalized_cubics hh (phase_five χ v)
  constructor
  · have he := four_poly false χ v hh
    change (h • normal χ v).charpoly = (X-C 1) * (h • genericBlock (χ.val v)).charpoly at he
    rw [he, g, ← hg, ← mul_assoc (C h), hC, one_mul, map_one]
  · have he := four_poly true χ v hh
    change (h • specialNormal χ v).charpoly =
      (X-C ((χ.val v)^3)) * (h • specialBlock (χ.val v)).charpoly at he
    rw [he, s, ← hs, ← mul_assoc (C h), hC, one_mul]

end BHP3Rect.Spectrum
