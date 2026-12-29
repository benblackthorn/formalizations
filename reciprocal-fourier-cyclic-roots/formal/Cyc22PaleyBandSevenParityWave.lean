module

public import Cyc22CapWave
public import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Parity

variable {K : Type*} [Field K] [CharP K 2]

/-- All frequencies belong to this one character of the eleven-element
index field. The codomain, not the index field, has characteristic two. -/
structure Wave (K : Type*) [Field K] where
  /-- Field-valued character function of the parity wave. -/
  cell : F → K
  zero : cell 0 = 1
  add : ∀ a b, cell (a+b) = cell a * cell b
  inj : Function.Injective cell

theorem binary_two (K : Type*) [Field K] [CharP K 2] : (2 : K) = 0 := by
  simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero K 2

theorem twice_zero (a : K) : a + a = 0 := by rw [← two_mul,binary_two,zero_mul]

theorem binary_eleven (K : Type*) [Field K] [CharP K 2] : (11 : K) = 1 := by
  calc
    _ = (2 : K) * 5 + 1 := by ring
    _ = 1 := by rw [binary_two,zero_mul,zero_add]

variable (w : Wave K)

omit [CharP K 2] in
theorem wave_ne (x : F) : w.cell x ≠ 0 := by
  intro h
  have hz := w.add x (-x)
  rw [add_neg_cancel,w.zero,h,zero_mul] at hz
  exact one_ne_zero hz

omit [CharP K 2] in
theorem wave_double (x : F) : w.cell (2*x) = w.cell x ^ 2 := by
  rw [two_mul,w.add,pow_two]

omit [CharP K 2] in
theorem wave_scale (x : F) (n : ℕ) : w.cell ((n : F)*x) = w.cell x ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,w.zero,pow_zero]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,w.add,ih,pow_succ]

omit [CharP K 2] in
theorem wave_sum {t : F} (ht : t ≠ 0) : (∑ r : F, w.cell (r*t)) = 0 := by
  have hu : w.cell t ≠ 1 := fun h => ht (w.inj (h.trans w.zero.symm))
  let T : F ≃ F := ⟨fun x => x+1,fun x => x-1,fun x => add_sub_cancel_right _ _,
    fun x => sub_add_cancel _ _⟩
  have he := Equiv.sum_comp T (fun r : F => w.cell (r*t))
  have h : (∑ r : F, w.cell (r*t)) * (w.cell t - 1) = 0 := by
    rw [mul_sub,mul_one,sub_eq_zero,Finset.sum_mul]
    rw [← he]
    simp only [show ∀ i, T i = i+1 from fun _ => rfl,add_mul,one_mul,w.add]
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hu)

theorem probe_wave (a b : F) :
    (∑ r : F, w.cell (r*a) * w.cell (r * -b)) = if a = b then 1 else 0 := by
  simp only [← w.add,← mul_add]
  by_cases h : a = b
  · simp [h,w.zero,ZMod.card,binary_eleven]
  · rw [ite_eq_right h,← sub_eq_add_neg,wave_sum w (sub_ne_zero.mpr h)]

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
