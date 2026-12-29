module

public import Cyc22PaleyBandSevenParityCycle
import Mathlib.Algebra.CharP.Lemmas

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

/-- Reversing a third power twice gives ninth power, so each nonzero
first sum would be an eighth root of unity in characteristic two. -/
theorem ninth_fixed (x : K) (hx : (x^3)^3 = x) : x^2 = x := by
  by_cases hz : x = 0
  · rw [hz,pow_two,zero_mul]
  have hu : x^8 = 1 := by
    apply mul_right_cancel₀ hz
    rw [one_mul,← pow_succ]
    rw [← pow_mul] at hx
    exact hx
  have he : (x+1)^(2^3) = 0 := by
    rw [add_pow_char_pow x 1 2 3,one_pow,show 2^3 = (8 : ℕ) from rfl,hu,twice_zero]
  have h₁ : x+1 = 0 := eq_zero_of_pow_eq_zero he
  have hf : x = 1 := add_right_cancel (h₁.trans (twice_zero 1).symm)
  rw [hf,one_pow]

omit [CharP K 2] in
theorem third_eval (w : Wave K) (k : F) (p : Panel) (h : p.total = 0) :
    first (tone w (-k)) p =
    tone w k p.b * tone w k p.c * tone w k p.d +
    tone w k p.a * tone w k p.c * tone w k p.d +
    tone w k p.a * tone w k p.b * tone w k p.d +
    tone w k p.a * tone w k p.b * tone w k p.c := by
  have ht : ∀ x y z u : F, x+y+z+u = 0 →
      tone w (-k) x = tone w k y * tone w k z * tone w k u := by
    intro x y z u he
    have hg : -k*x = k*y+k*z+k*u := by
      calc
        _ = k*y+k*z+k*u-k*(x+y+z+u) := by ring
        _ = _ := by rw [he,mul_zero,sub_zero]
    simp only [tone,hg,w.add]
  unfold Panel.total at h
  rw [first,ht _ _ _ _ h,ht p.b p.a p.c p.d (by rw [add_comm p.b p.a,h]),
    ht p.c p.a p.b p.d (by rw [← h]; ring),ht p.d p.a p.b p.c (by rw [← h]; ring)]

theorem third_squares (w : Wave K) (p : Panel)
    (h : ∀ k, k ≠ 0 → first (tone w k) p ^ 3 = first (tone w (-k)) p) :
    ∀ k, first (tone w k) p ^ 2 = first (tone w k) p := by
  intro k
  by_cases hk : k = 0
  · rw [hk,first_zero,pow_two,zero_mul]
  apply ninth_fixed
  rw [h k hk,h (-k) (neg_ne_zero.mpr hk),neg_neg]

theorem third_survives (w : Wave K) (p : Panel)
    (h : ∀ k, k ≠ 0 → first (tone w k) p ^ 3 = first (tone w (-k)) p) :
    False := by
  let R := fun t : Panel => ∀ z, twins (deltaAt K z) t = first (deltaAt K z) t
  have hr : R p := by
    intro z
    rw [← twins_probe w,← first_probe w]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← first_pair,third_squares w p h]
  have hm : ∀ x ∈ p.points, 0 + 2*x ∈ p.points := by
    refine p.every hr ?_ (fun x => 0 + 2*x ∈ p.points) ?_
    · intro t ht z
      rw [twins_turn,first_turn,ht z]
    · intro t ht h₁ _
      rw [zero_add,← h₁,t.mem]
      by_contra bad
      have he := (ht (2*t.a)).symm.trans (twins_single (K := K) t)
      have h₁' : t.a ≠ 2*t.a := fun e => bad (.inl e.symm)
      have h₂ : t.b ≠ 2*t.a := fun e => bad (.inr (.inl e.symm))
      have h₃ : t.c ≠ 2*t.a := fun e => bad (.inr (.inr (.inl e.symm)))
      have h₄ : t.d ≠ 2*t.a := fun e => bad (.inr (.inr (.inr e.symm)))
      simp [first,deltaAt,h₁',h₂,h₃,h₄] at he
  rcases small_order p.card (by decide : (2 : F) ≠ 0)
      (show (0 : F) + 2*0 = 0 by ring) hm with h₃|h₄
  · exact (by decide : (2 : F)^3 ≠ 1) h₃
  · exact (by decide : (2 : F)^4 ≠ 1) h₄

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
