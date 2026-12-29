module

public import Cyc22DigitsLabelCentralNewton
import Mathlib.Tactic.IntervalCases

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The double maps to zero and is kept. One is the missing site. -/
@[expose] def bucket (m : F) : Keys :=
  Finset.univ.filter (fun t : F => t ≠ 1 ∧ quint m t = 0)

/-- Eleven possible scalar sums, eleven possible single keys.
Only the two large fibres require a character readback. -/
theorem table (m : F) : 5 ≤ (bucket m).card →
    (m = 10 ∧ ∀ t ∈ bucket m, t = 0 ∨ t^5 = 1) ∨
    (m = 5 ∧ ∀ t ∈ bucket m, (1-t)^5 = 1) := by
  have hl := ZMod.val_lt m
  rw [← ZMod.natCast_zmod_val m]
  generalize m.val = n at hl ⊢
  interval_cases n <;> decide

variable {D : Keys} {u v : F}

theorem punctured {m : F} (hc : D.card = 5) (h : Four D (localKey u v) m)
    (hu : u ∈ D) (hv : v ∉ D) :
    (∀ x ∈ D, x ≠ u → (x-u)^5 = (v-u)^5) ∨
    (∀ x ∈ D, (x-v)^5 = (u-v)^5) := by
  have hn : v-u ≠ 0 := sub_ne_zero.mpr fun e => hv (e.symm ▸ hu)
  have he (x : F) : localKey u v x * (v-u) = x-u := div_mul_cancel₀ _ hn
  have hi : Function.Injective (localKey u v) := by
    intro x y e
    exact sub_left_inj.mp (by rw [← he x,← he y,e])
  have ht (x : F) (hx : x ∈ D) : localKey u v x ∈ bucket m := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · intro e
      have hx' := he x
      rw [e,one_mul] at hx'
      exact hv ((sub_left_inj.mp hx').symm ▸ hx)
    · rw [quint_const hc h hx hu]
      simp [localKey,quint]
  have hs : D.image (localKey u v) ⊆ bucket m := by
    intro t hmem
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hmem
    exact ht x hx
  have hn' := Finset.card_le_card hs
  rw [Finset.card_image_of_injective D hi,hc] at hn'
  rcases table m hn' with ⟨_,h₁⟩|⟨_,h₂⟩
  · left
    intro x hx hne
    have h0 : localKey u v x ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) hn
    rw [← he x,mul_pow,(h₁ _ (ht _ hx)).resolve_left h0,one_mul]
  · right
    intro x hx
    have e : x-v = (1-localKey u v x)*(u-v) := by
      rw [← neg_sub v u,mul_neg,sub_mul,one_mul,he]
      ring
    rw [e,mul_pow,h₂ _ (ht _ hx),one_mul]

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
