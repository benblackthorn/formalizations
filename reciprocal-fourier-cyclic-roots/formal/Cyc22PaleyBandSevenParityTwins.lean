module

public import Cyc22PaleyBandSevenParityCycle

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

omit [CharP K 2] in
/-- For each member x, an occurrence of 2x among sums of distinct
members comes from two other members. The fourth is recovered, not
chosen, and equals total − 3x. -/
theorem fourth_key (p : Panel) (h : second (deltaAt K (2*p.a)) p = 1) :
    p.total + (-3)*p.a ∈ p.points := by
  have hw : ∀ x : F, p.a+x = 2*p.a ↔ x = p.a := by
    intro x
    rw [two_mul,add_right_inj]
  have he : p.b+p.c = 2*p.a ∨ p.b+p.d = 2*p.a ∨ p.c+p.d = 2*p.a := by
    by_contra bad
    have h₁ : p.b+p.c ≠ 2*p.a := fun x => bad (.inl x)
    have h₂ : p.b+p.d ≠ 2*p.a := fun x => bad (.inr (.inl x))
    have h₃ : p.c+p.d ≠ 2*p.a := fun x => bad (.inr (.inr x))
    simp [second,deltaAt,hw,p.ab.symm,p.ac.symm,p.ad.symm,h₁,h₂,h₃] at h
  rw [Panel.mem]
  unfold Panel.total
  rcases he with h₁|h₂|h₃
  · right; right; right
    calc
      _ = p.b+p.c-2*p.a+p.d := by ring
      _ = _ := by rw [h₁,sub_self,zero_add]
  · right; right; left
    calc
      _ = p.b+p.d-2*p.a+p.c := by ring
      _ = _ := by rw [h₂,sub_self,zero_add]
  · right; left
    calc
      _ = p.c+p.d-2*p.a+p.b := by ring
      _ = _ := by rw [h₃,sub_self,zero_add]

theorem second_twins (w : Wave K) (p : Panel)
    (h : ∀ k, k ≠ 0 → first (tone w k) p ^ 2 = second (tone w k) p) :
    False := by
  let R := fun t : Panel => ∀ z, second (deltaAt K z) t = twins (deltaAt K z) t
  have hr : R p := by
    intro z
    rw [← second_probe w,← twins_probe w]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← first_pair]
    by_cases hk : k = 0
    · rw [hk,second_zero,first_zero,pow_two,zero_mul,zero_mul,zero_mul]
    · rw [h k hk]
  have hm : ∀ x ∈ p.points, p.total + (-3)*x ∈ p.points := by
    refine p.every hr ?_ (fun x => p.total + (-3)*x ∈ p.points) ?_
    · intro t ht z
      rw [second_turn,twins_turn,ht z]
    · intro t ht h₁ h₂
      rw [← h₁,← h₂]
      exact fourth_key (K := K) t ((ht (2*t.a)).trans (twins_single (K := K) t))
  have hf : p.total + -3 * (3 * p.total) = 3 * p.total := by
    calc
      _ = 3 * p.total - (11 : F) * p.total := by ring
      _ = _ := by rw [show (11 : F) = 0 by decide,zero_mul,sub_zero]
  rcases small_order p.card (by decide : (-3 : F) ≠ 0) hf hm with h₃|h₄
  · exact (by decide : (-3 : F)^3 ≠ 1) h₃
  · exact (by decide : (-3 : F)^4 ≠ 1) h₄

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
