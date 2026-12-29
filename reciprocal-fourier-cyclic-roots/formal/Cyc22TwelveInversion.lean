module

public import Cyc22TwelveEntry
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

/-- Positive-frequency Fourier sum over the eleven residues. -/
@[expose] def signal (q : C22ProjectiveRoot) (f : K → ℂ) (v : K) : ℂ :=
  ∑ x, f x * phase q (x*v)

/-- Unnormalized Fourier sum with negative phase. -/
@[expose] def dual (q : C22ProjectiveRoot) (g : K → ℂ) (x : K) : ℂ :=
  ∑ v, g v * phase q (-(x*v))

theorem orthogonal (q : C22ProjectiveRoot) (z : K) :
    (∑ v : K, phase q (z*v)) = if z = 0 then 11 else 0 := by
  by_cases hz : z = 0
  · simp [hz, phase_zero, K, ZMod.card]
  rw [ite_eq_right hz]
  have hn : phase q z - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    rw [← phase_zero q]
    exact (phase_inj q).ne hz
  refine (mul_eq_zero.mp ?_).resolve_left hn
  rw [sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
  calc
    _ = ∑ v : K, phase q (z * (v+1)) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [mul_add, mul_one, add_comm, phase_add]
    _ = _ := Equiv.sum_comp (Equiv.addRight (1 : K)) (fun v => phase q (z*v))

theorem inverse_left (q : C22ProjectiveRoot) (f : K → ℂ) (x : K) :
    dual q (signal q f) x = 11 * f x := by
  unfold dual signal
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y : K, f y * ∑ v : K, phase q ((y-x)*v) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [mul_assoc, ← phase_add, sub_mul, sub_eq_add_neg]
    _ = _ := by
      simp only [orthogonal, sub_eq_zero, mul_ite]
      simp [mul_comm]

theorem inverse_right (q : C22ProjectiveRoot) (g : K → ℂ) (v : K) :
    signal q (dual q g) v = 11 * g v := by
  unfold signal dual
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ w : K, g w * ∑ x : K, phase q ((v-w)*x) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_assoc, ← phase_add, show -(x*w) + x*v = (v-w)*x by ring]
    _ = _ := by
      simp only [orthogonal, sub_eq_zero, mul_ite]
      simp [mul_comm]

/-- Inverse Fourier transform with the factor one eleventh. -/
@[expose] def invert (q : C22ProjectiveRoot) (g : K → ℂ) (x : K) :=
  (11 : ℂ)⁻¹ * dual q g x

theorem reconstruct (q : C22ProjectiveRoot) (g : K → ℂ) :
    signal q (invert q g) = g := by
  funext v
  have h : signal q (invert q g) v = (11 : ℂ)⁻¹ * signal q (dual q g) v := by
    simp only [signal, invert, Finset.mul_sum, mul_assoc]
  rw [h, inverse_right, inv_mul_cancel_left₀ (by norm_num : (11 : ℂ) ≠ 0)]

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
