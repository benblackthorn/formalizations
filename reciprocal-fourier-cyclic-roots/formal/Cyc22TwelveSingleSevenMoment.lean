module

public import Cyc22TwelveInversion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The two columns of the small pencil are the two adjacent, negatively indexed moments. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Negative-frequency Fourier sum of the word over nonzero residues. -/
@[expose] noncomputable def moment (q : C22ProjectiveRoot) (s : K → ℂ) (x : K) : ℂ :=
  ∑ v ∈ Finset.univ.erase (0 : K), s v * phase q (-(x*v))

/-- Constant nontrivial linear combination of two successive Fourier moments on a set. -/
@[expose] def Four (q : C22ProjectiveRoot) (C : Finset K) (s : K → ℂ) : Prop :=
  ∃ a b D : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
    ∀ x ∈ C, a * moment q s x + b * moment q s (x - 1) = D

variable {q : C22ProjectiveRoot} {s g : K → ℂ} {a b : ℂ}

theorem missing_value
    (h : ∀ v : K, v ≠ 0 → g v = s v * (a + b * phase q v)) (x : K) :
    dual q g x = g 0 + (a * moment q s x + b * moment q s (x-1)) := by
  unfold dual moment
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
  rw [mul_zero, neg_zero, phase_zero, mul_one]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro v hv
  rw [h v (Finset.mem_erase.mp hv).1, show -((x-1)*v) = v + -(x*v) by ring,
    phase_add]
  ring

theorem no_major_only (q : C22ProjectiveRoot) (f : K → ℂ)
    {x : K} (hx : f x = 0) (h : ∀ v : K, v ≠ 0 → signal q f v = 0) :
    f = 0 := by
  have hconst (y : K) : 11 * f y = signal q f 0 := by
    have hh : ∀ v : K, v ≠ 0 → signal q f v =
        (0 : ℂ) * ((0 : ℂ) + (0 : ℂ) * phase q v) := by
      intro v hv
      simp only [h v hv, zero_mul]
    have step := missing_value (q := q) (s := fun _ => 0) (a := 0) (b := 0)
      (g := signal q f) hh y
    simpa only [inverse_left, zero_mul, zero_add, add_zero] using step
  have hzero : signal q f 0 = 0 := by rw [← hconst x, hx, mul_zero]
  funext y
  exact (mul_eq_zero.mp ((hconst y).trans hzero)).resolve_left (by norm_num)

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
