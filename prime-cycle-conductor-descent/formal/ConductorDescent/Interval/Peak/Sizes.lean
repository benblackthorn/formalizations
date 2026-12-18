module

public import ConductorDescent.Interval.SingleCuts

/-!
# The two products for a distance with two marked incidences
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

/-- A full slot and a mark in either order. -/
structure Edge (p : ℕ) (G : Type u) where
  /-- Source sites of a transition between the full slot and the mark. -/
  left : Finset G
  /-- Target sites of a transition between the full slot and the mark. -/
  right : Finset G
  sizes : (left.card = p ∧ right.card + 1 = p) ∨ (right.card = p ∧ left.card + 1 = p)

namespace Edge

variable (e f : Edge p G)

/-- The right lags occupied by at least one transition. -/
@[expose]
noncomputable def support : Finset G := univ.filter fun t => 0 < cuts e.left e.right t

theorem mem {t : G} : t ∈ e.support ↔ 0 < cuts e.left e.right t := by
  simp [support]

theorem hit {x y : G} (hx : x ∈ e.left) (hy : y ∈ e.right) : x⁻¹ * y ∈ e.support :=
  e.mem.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, by simpa using hy⟩⟩)

theorem product {t : G} (ht : t ∈ e.support) :
    ∃ x ∈ e.left, ∃ y ∈ e.right, x⁻¹ * y = t := by
  obtain ⟨x,hx⟩ := card_pos.mp (e.mem.mp ht)
  exact ⟨x,(mem_filter.mp hx).1,x*t,(mem_filter.mp hx).2,inv_mul_cancel_left x t⟩

omit [Fintype G] in
theorem lt (t : G) : cuts e.left e.right t < p := by
  have hr : cuts e.left e.right t ≤ e.right.card := by
    rw [← cuts_inv]
    exact card_filter_le _ _
  have hl : cuts e.left e.right t ≤ e.left.card := card_filter_le _ _
  rcases e.sizes with h | h <;> omega

theorem mass : ∑ t, cuts e.left e.right t = p * (p - 1) := by
  rw [cuts_sum]
  rcases e.sizes with ⟨h,k⟩ | ⟨h,k⟩
  · rw [h,show e.right.card = p - 1 by omega]
  rw [h,show e.left.card = p - 1 by omega,Nat.mul_comm]

end Edge

/-- Both incidences occupy the same 2p−2 lags, each with pooled weight p. -/
structure Joined (e f : Edge p G) (K : Finset G) : Prop where
  first : e.support = K
  second : f.support = K
  total : K.card + 2 = 2*p
  weight : ∀ t ∈ K, cuts e.left e.right t + cuts f.left f.right t = p

theorem join (e f : Edge p G) (lo : 2 ≤ p)
    (dvd : ∀ t, p ∣ cuts e.left e.right t + cuts f.left f.right t) :
    Joined e f e.support := by
  have step (t : G) :
      cuts e.left e.right t + cuts f.left f.right t = if t ∈ e.support then p else 0 := by
    have bound := e.lt t
    have bound' := f.lt t
    have dv := dvd t
    by_cases ht : t ∈ e.support
    · rw [ite_eq_left ht]
      have pos := e.mem.mp ht
      obtain ⟨k,hk⟩ := dv
      have le : k < 2 := by
        by_contra! ge
        have := Nat.mul_le_mul_left p ge
        omega
      interval_cases k <;> simp at hk <;> omega
    rw [ite_eq_right ht]
    rw [e.mem] at ht
    by_contra! ne
    have := Nat.le_of_dvd (show 0 < cuts e.left e.right t + cuts f.left f.right t by omega) dv
    omega
  refine ⟨rfl,?_,?_,fun t ht => (step t).trans (ite_eq_left ht)⟩
  · ext t
    have wt := step t
    have lt := e.lt t
    rw [f.mem]
    by_cases hh : t ∈ e.support
    · rw [ite_eq_left hh] at wt
      exact iff_of_true (by omega) hh
    rw [ite_eq_right hh] at wt
    exact iff_of_false (by omega) hh
  have eq := sum_congr (s₁ := univ) rfl (fun t _ => step t)
  rw [sum_add_distrib,e.mass,f.mass,← sum_filter] at eq
  simp only [sum_const,filter_mem_eq_inter,univ_inter,nsmul_eq_mul,Nat.cast_id] at eq
  have size : (p - 1) + (p - 1) = e.support.card := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p by omega)
    rw [Nat.mul_add,eq,Nat.mul_comm]
  omega

end ConductorDescent.Interval.Peak
