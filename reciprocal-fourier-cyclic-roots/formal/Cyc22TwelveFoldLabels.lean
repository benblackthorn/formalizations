module

public import Cyc22TwelveCyclotomic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace Fold

/-- Fold independently at each labelled exponent. No injectivity is needed for reindexing. -/
@[expose] def collect {I : Type} [Fintype I] (t : I → K) (f : I → ℚ) (j : K) : ℚ :=
  ∑ i, if t i = j then f i else 0

theorem collect_mass {I : Type} [Fintype I] (t : I → K) (f : I → ℚ) :
    (∑ j, collect t f j) = ∑ i, f i := by
  unfold collect
  rw [Finset.sum_comm]
  simp

theorem collect_eval {I : Type} [Fintype I] (q : C22ProjectiveRoot) (t : I → K) (f : I → ℚ) :
    (∑ j, algebraMap ℚ ℂ (collect t f j) * phase q j) =
      ∑ i, algebraMap ℚ ℂ (f i) * phase q (t i) := by
  unfold collect
  simp_rw [map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [apply_ite,ite_mul]

theorem injective_zero {I : Type} [Fintype I] (q : C22ProjectiveRoot)
    (t : I → K) (f : I → ℚ) (ht : Function.Injective t)
    (hs : (∑ i, f i) = 0) (he : (∑ i, algebraMap ℚ ℂ (f i) * phase q (t i)) = 0) :
    ∀ i, f i = 0 := by
  classical
  have h := zero_sum q ((collect_eval q t f).trans he) ((collect_mass t f).trans hs)
  intro i
  simpa [collect,ht.eq_iff] using h (t i)

theorem independent_pair (q : C22ProjectiveRoot) {z : K} (hz : z ≠ 0)
    {a b : ℚ} (h : algebraMap ℚ ℂ a - algebraMap ℚ ℂ b * phase q z = 0) :
    a = 0 ∧ b = 0 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let f : K → ℚ := fun j => (if j = 0 then a else 0) - (if j = z then b else 0)
  have hf : (∑ j, algebraMap ℚ ℂ (f j) * phase q j) = 0 := by
    simpa [f, map_sub, sub_mul, Finset.sum_sub_distrib,
      apply_ite (algebraMap ℚ ℂ), ite_mul, phase_zero] using h
  have hn : -z ≠ z := by
    intro hh
    exact (mul_ne_zero (by decide : (2 : K) ≠ 0) hz)
      (by rw [two_mul]; exact (congrArg (· + z) hh.symm).trans (neg_add_cancel z))
  have hc := constant q hf
  have he : f 10 = 0 := (hc (-z)).symm.trans (by simp [f,hz,hn])
  constructor
  · simpa [f,Ne.symm hz] using (hc 0).trans he
  · simpa [f,hz] using (hc z).trans he

end Fold

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
