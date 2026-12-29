module

public import RFT31ShortIndicator
import Mathlib.Data.Finset.Card

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.ShortRelation

open scoped Classical

variable {ι : Type} {s : Finset ι} {a : ι → ℤ} {z : ι → ℂ} {N M p e : ℕ}

theorem missing_value (hp : 0 < p) (hl : s.card < p) (f : ι → ℂ) :
    ∃ t : ℂ, t ^ p = 1 ∧ ∀ i ∈ s, f i ≠ t := by
  let ξ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hξ : IsPrimitiveRoot ξ p := Complex.isPrimitiveRoot_exp p hp.ne'
  have hc : (s.image f).card < ((Finset.range p).image (ξ ^ ·)).card := by
    rw [Finset.card_image_of_injOn hξ.injOn_pow, Finset.card_range]
    exact lt_of_le_of_lt Finset.card_image_le hl
  obtain ⟨t, ht, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
  refine ⟨ξ ^ j, ?_, fun i hi he => hx (Finset.mem_image.mpr ⟨i, hi, he⟩)⟩
  rw [← pow_mul, Nat.mul_comm, pow_mul, hξ.pow_eq_one, one_pow]

theorem absent_zero (hp : 0 < p) (hz : ∀ i ∈ s, z i ^ (e * p) = 1)
    (a : ι → ℤ) (hl : s.card < p) :
    ∃ t : ℂ, t ≠ 0 ∧ (∑ j ∈ Finset.range p, moment s a z e j / t ^ j) = 0 := by
  obtain ⟨t, ht, hmiss⟩ := missing_value hp hl (fun i => z i ^ e)
  refine ⟨t, nonzero hp ht, ?_⟩
  have he : piece s z e t = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    exact hmiss i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  rw [filter_identity hp hz a ht, he]
  simp [weighted]

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.ShortRelation
