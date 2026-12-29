module

public import Cyc22DigitsLabelCentralRows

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

variable {C D : Keys} {i d : ℕ} {u v : F}

theorem hole_row (p : Pencil C D 8 3) (hh : (C ∪ D)ᶜ = {v})
    (hu : u ∈ C ∩ D) (hd : d = 1 ∨ d = 2) (hi : i ≤ 1) :
    mom D (fun x => x-v) (d+i) = u^d * mom D (fun x => x-v) i := by
  obtain ⟨a,b,hn,h₀,hr⟩ := rows p hd
  have hu' := h₀ u hu
  have hb : b ≠ 0 := by
    intro he
    rw [he,zero_mul,add_zero] at hu'
    exact hn ⟨hu',he⟩
  have hv := hr (fun x => x-v) i (by
    intro x hx
    have hm := Finset.mem_compl.mpr hx
    rw [hh,Finset.mem_singleton] at hm
    rw [hm,sub_self]) (by
    intro P hp
    have ht (x : F) :
        P.eval x * ((x-v) * x^i) = P.eval x * x^(i+1) - v * (P.eval x * x^i) := by
      rw [pow_succ]
      ring
    simp only [ht,Finset.sum_sub_distrib,← Finset.mul_sum,
      field_zero hp (by decide) (i+1) (by omega),field_zero hp (by decide) i (by omega),
      mul_zero,sub_zero])
  apply mul_left_cancel₀ hb
  rw [eq_neg_of_add_eq_zero_left hu',neg_mul,neg_add_eq_zero] at hv
  rw [← mul_assoc]
  exact hv.symm

/-- The degree-three test for a full negative layer, and the
degree-two test after a puncture, both follow by the same shift. -/
theorem extend_row (m : ℕ → F) (x : F) (r : ℕ)
    (h : ∀ i ≤ r, m (1+i) = x * m i)
    (k : ∀ i ≤ r, m (2+i) = x^2 * m i) :
    ∀ i ≤ r+1, m (i+1) = x * m i := by
  intro i hi
  rcases le_or_gt i r with hl|hg
  · rw [Nat.add_comm]
    exact h i hl
  · have he : i = r+1 := by omega
    rw [he,show r+1+1 = 2+r by omega,k _ le_rfl,Nat.add_comm r 1,h _ le_rfl]
    ring

theorem hole_drift (p : Pencil C D 8 3) (hh : (C ∪ D)ᶜ = {v}) (hu : u ∈ C ∩ D) :
    ∀ i ≤ 2, mom D (fun x => x-v) (i+1) = u * mom D (fun x => x-v) i := by
  apply extend_row _ _ 1
  · intro i hi
    simpa only [pow_one] using hole_row p hh hu (.inl rfl) hi
  · exact fun _ hi => hole_row p hh hu (.inr rfl) hi

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
