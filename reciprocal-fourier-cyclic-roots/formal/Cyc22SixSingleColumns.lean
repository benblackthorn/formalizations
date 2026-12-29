module

public import Cyc22SixSinglePowerCard
public import Cyc22SquareKeys
public import Cyc22SixSingleInsert

/-! Translate the signed physical column powers without choosing another root. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Both classes in the actual residue-minus-z coordinate. -/
@[expose] def OffsetKeys (V : Shore) (β : Fin 2) (z l : F) : Prop :=
  (∀ w : F, z+w ∈ keys V β ↔ w^5 = -(l^5)) ∧
    ∀ w : F, z+w ∈ keys V (opposite β) ↔ w^5 = l^5 ∧ w ≠ l

private theorem signed_pair (β δ : Fin 2) (hp : β.val + δ.val = 1) :
    δ = opposite β := by
  revert hp
  fin_cases β <;> fin_cases δ <;> decide

theorem offset_keys {V : Shore} {β δ : Fin 2} {z d : F}
    (hp : β.val + δ.val = 1) (hd : d ≠ 0)
    (h₀ : ∀ r : F, z+d*r ∈ keys V β ↔ r^5 = -1)
    (h₁ : ∀ r : F, z+d*r ∈ keys V δ ↔ r^5 = 1 ∧ r ≠ -2) :
    d*(-2) ≠ 0 ∧ OffsetKeys V β z (d*(-2)) := by
  have hn : d^5 ≠ 0 := pow_ne_zero 5 hd
  have he : (d*(-2))^5 = d^5 := by
    rw [mul_pow, show (-2:F)^5 = 1 by decide, mul_one]
  have hr (w : F) : ∃ r, w = d*r :=
    ⟨w/d, (by rw [mul_comm, div_mul_cancel₀ _ hd])⟩
  rw [signed_pair β δ hp] at h₁
  refine ⟨mul_ne_zero hd (by decide), ?_, ?_⟩
  · intro w
    obtain ⟨r, rfl⟩ := hr w
    rw [h₀, he, mul_pow]
    constructor
    · intro h
      rw [h, mul_neg_one]
    intro h
    exact mul_left_cancel₀ hn (h.trans (mul_neg_one _).symm)
  intro w
  obtain ⟨r, rfl⟩ := hr w
  rw [h₁, he, mul_pow]
  constructor
  · rintro ⟨hh, hne⟩
    exact ⟨by rw [hh, mul_one], fun h => hne (mul_left_cancel₀ hd h)⟩
  rintro ⟨hh, hne⟩
  exact ⟨mul_left_cancel₀ hn (hh.trans (mul_one _).symm),
    fun h => hne (congrArg (fun t => d*t) h)⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
