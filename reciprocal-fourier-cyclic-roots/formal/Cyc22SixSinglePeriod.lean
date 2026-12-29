module

public import Cyc22SixSingleData
public import Cyc22SevenGauss

/-! Complete the actual minority offsets at the omitted residue. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The minority offsets measured from z, before restoring the missing l. -/
@[expose] def PowerMask (D : Finset F) (l : F) : Prop :=
  ∀ w, w ∈ D ↔ w^5 = l^5 ∧ w ≠ l

/-- Moment augmented by the wave at a specified offset. -/
@[expose] noncomputable def price (q : C22ProjectiveRoot) (D : Finset F)
    (l t : F) : ℂ := moment q D t + capWave q (l*t)

variable {D : Finset F} {l t u : F} (q : C22ProjectiveRoot)

theorem completed (hd : PowerMask D l) (w : F) :
    w ∈ insert l D ↔ w^5 = l^5 := by
  rw [Finset.mem_insert, hd w]
  by_cases h : w = l
  · simp [h]
  simp [h]

theorem price_sum (hd : PowerMask D l) (t : F) :
    price q D l t = ∑ w ∈ insert l D, capWave q (w*t) := by
  have hl : l ∉ D := fun h => ((hd l).mp h).2 rfl
  have hf : (Finset.univ : Finset F).filter (fun x => x ∈ D) = D := by
    ext x
    simp
  rw [price, Finset.sum_insert hl, add_comm]
  simp only [moment, digit, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, hf]

theorem price_held (hd : PowerMask D l) (ht : t ≠ 0) (hu : u ≠ 0)
    (he : t^5 = u^5) : price q D l t = price q D l u := by
  rw [price_sum q hd, price_sum q hd]
  refine Finset.sum_bij' (fun w _ => w*t/u) (fun w _ => w*u/t) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    rw [completed hd, div_pow, mul_pow, he, mul_div_cancel_right₀ _ (pow_ne_zero _ hu)]
    exact (completed hd w).mp hw
  · intro w hw
    rw [completed hd, div_pow, mul_pow, ← he, mul_div_cancel_right₀ _ (pow_ne_zero _ ht)]
    exact (completed hd w).mp hw
  · intro w _
    rw [div_mul_cancel₀ _ hu, mul_div_cancel_right₀ _ ht]
  · intro w _
    rw [div_mul_cancel₀ _ ht, mul_div_cancel_right₀ _ hu]
  intro w _
  rw [div_mul_cancel₀ _ hu]

theorem opposite_fifth (ht : t ≠ 0) (hu : u ≠ 0) (h : t^5 ≠ u^5) :
    t^5 = -(u^5) := by
  rcases fifth_sign t ht with h₁ | h₁ <;> rcases fifth_sign u hu with h₂ | h₂
  · exact (h (h₁.trans h₂.symm)).elim
  · rw [h₁, h₂, neg_neg]
  · rw [h₁, h₂]
  · exact (h (h₁.trans h₂.symm)).elim

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
