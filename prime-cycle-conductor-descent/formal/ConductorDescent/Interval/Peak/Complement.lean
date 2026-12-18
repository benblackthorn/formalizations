module

public import ConductorDescent.Interval.Peak.Integral
import Mathlib.Tactic.Linarith

/-!
# The same second moment with the first parity class complemented
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Exit

variable {S T B H : Finset G}

private theorem complementMoment (S H : Finset G) (size : S.card = 2*p)
    (n : Fintype.card G = 4*p-1) (pos : 0 < p) :
    (∑ x, visits Sᶜ H x ^ 2) + H.card^2 = ∑ x, visits S H x ^ 2 := by
  have id (x : G) : visits Sᶜ H x ^ 2 + 2 * H.card * visits S H x =
      H.card^2 + visits S H x ^ 2 := by
    have eq : visits S H x + visits Sᶜ H x = H.card := by
      simp only [visits,mem_compl]
      exact card_filter_add_card_filter_not _
    rw [← eq]
    ring
  have e := sum_congr (s₁ := univ) rfl (fun x _ => id x)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,first,size,sum_const,card_univ,smul_eq_mul] at e
  have ord : Fintype.card G + 1 = 4*p := by omega
  have r := congrArg (fun i => i*H.card^2) ord
  nlinarith only [e,r]

/-- Fewer than p lags can miss every transition from a full block into
the even sites. Both moments use the same set of lags. -/
theorem Census.complement (c : Census p S T) (odd : Odd p)
    (b : B.card = p) (h : H.card = p) (zero : ∀ x ∈ B, visits Sᶜ H x = 0) : False := by
  have n := c.n
  have lo := c.lo
  have eq := complementMoment S H c.a c.n (by omega)
  have upper := c.upper H
  rw [← eq,h] at upper
  obtain ⟨i,hi⟩ := odd
  let j := i-5
  have size : p = 2*j+11 := by unfold j; omega
  have s : Sᶜ.card = 4*j+21 := by have := c.a; rw [card_compl]; omega
  have m : Bᶜ.card = 6*j+32 := by rw [card_compl]; omega
  have ord : Fintype.card G = 8*j+43 := by omega
  have l := lower Sᶜ H B zero (j+7)
  have r := lower T H ∅ (by simp) (j+5)
  rw [h,s,m,size] at l
  rw [h,c.b,compl_empty,card_univ,ord,size] at r
  rw [size] at upper
  nlinarith only [l,r,upper,Nat.zero_le (j^3),Nat.zero_le (j^2),Nat.zero_le j]

end Exit

end ConductorDescent.Interval.Peak
