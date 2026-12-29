module

public import BHMainPlantCharacters

public import BHT11LevelsStatement
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import BHMainPlantOrthogonal

public section

noncomputable section

namespace BHMain.Exceptional
open BHT11Amplify
open scoped ComplexConjugate BigOperators

private theorem real_power {k : ℕ} [NeZero k] {r : ℝ} (hr : 0 ≤ r)
    (h : r ^ k = 1) : r = 1 := by
  have hk := NeZero.ne k
  rw [show k = (k-1)+1 by omega, pow_succ] at h
  rcases lt_trichotomy r 1 with lo | eq | hi
  · have bound : ∀ j : ℕ, r ^ j ≤ 1 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ]
        exact (mul_le_mul_of_nonneg_right ih hr).trans (by simpa using lo.le)
    have hh := mul_le_mul_of_nonneg_right (bound (k-1)) hr
    linarith
  · exact eq
  · have bound : ∀ j : ℕ, 1 ≤ r ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ]
        exact (show (1 : ℝ) ≤ 1 * r by simpa using hi.le).trans
          (mul_le_mul_of_nonneg_right ih hr)
    have hh := mul_le_mul_of_nonneg_right (bound (k-1)) hr
    linarith

variable {k : ℕ} [NeZero k] {z : ℂ}

export BHMain.Plant.Fourier (phase)

/-- Fourier matrix on residues modulo `k` with phase base `z`. -/
@[expose] def fourier (k : ℕ) (z : ℂ) : Matrix (ZMod k) (ZMod k) ℂ :=
  Matrix.of fun i j => phase z (i*j)

omit [NeZero k] in
theorem phase_power (hz : IsPrimitiveRoot z k) (a : ZMod k) :
    phase z a ^ k = 1 := by
  unfold phase
  rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]

theorem phase_flat (hz : IsPrimitiveRoot z k) (a : ZMod k) :
    phase z a * conj (phase z a) = 1 := by
  have h : ‖phase z a‖ ^ k = 1 := by
    rw [← norm_pow, phase_power hz, norm_one]
  have he := real_power (norm_nonneg _) h
  rw [Complex.mul_conj', he]
  norm_num

theorem phase_add (hz : IsPrimitiveRoot z k) (a b : ZMod k) :
    phase z (a+b) = phase z a * phase z b := by
  have reduce (n : ℕ) : z ^ (n % k) = z ^ n := by
    calc
      _ = z ^ (n % k + k * (n / k)) := by
        rw [pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  unfold phase
  rw [ZMod.val_add, reduce, pow_add]

theorem fourier_hadamard (hz : IsPrimitiveRoot z k) :
    hadamard (fourier k z) := by
  have flat (i j : ZMod k) : fourier k z i j * conj (fourier k z i j) = 1 :=
    phase_flat hz (i*j)
  refine ⟨flat, ?_, ?_⟩
  · intro i
    simp_rw [flat]
    simp
  · intro i t ne
    calc
      _ = ∑ j : ZMod k, phase z ((i-t)*j) := by
        apply Finset.sum_congr rfl
        intro j _
        change phase z (i*j) * conj (phase z (t*j)) = _
        have e : i*j = (i-t)*j + t*j := by ring
        rw [e, phase_add hz, mul_assoc, phase_flat hz, mul_one]
      _ = 0 := BHMain.Plant.Fourier.scalar_vanish hz (sub_ne_zero.mpr ne)

end BHMain.Exceptional
