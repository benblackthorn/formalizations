module

public import ConductorDescent.Interval.Peak.Form
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The numerical properties of the four blocks
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Full

open scoped ComplexOrder

/-- Sufficient properties of the four lag functions. -/
structure Setup (k : Bool → Bool → G → ℝ) : Prop where
  psd : (block k).PosSemidef
  rows : ∀ i j, ∑ t, k i j t = 1
  diagonal : ∀ i, k i i 1 = 3
  off : ∀ i t, t ≠ 1 → |k i i t| ≤ 1
  sign : ∀ i j, i ≠ j → ∀ t, k i j t ^ 2 = 1

private theorem rowsum (hp : 0 < p) (n : Fintype.card G = 4*p-1)
    (S : Bool → Side p G) (i j : Bool) : ∑ t, kernel S i j t = 1 := by
  have e : (Fintype.card G:ℝ) + 1 = 4*(p:ℝ) := by
    exact_mod_cast (show Fintype.card G + 1 = 4*p by omega)
  have nz : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [kernel,sum_sub_distrib,← mul_sum,← Nat.cast_sum,Side.total,
    sum_const,card_univ,nsmul_eq_mul,mul_one]
  push_cast
  field_simp
  linear_combination -e

theorem setup {X Y : Side p G} (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (dv : ∀ t, p ∣ X.entry Y t) : ∃ k : Bool → Bool → G → ℝ, Setup k := by
  let S (i : Bool) := if i then X else Y
  have pos : 0 < p := by omega
  have hp : 0 < (p:ℝ) := by exact_mod_cast pos
  obtain ⟨bin,l,r⟩ := overlap_bounds lo n dv
  refine ⟨kernel S,positive S pos n,rowsum pos n S,?_,?_,?_⟩
  · intro i
    rw [kernel,Side.diag]
    push_cast
    field_simp
    ring
  · intro i t ht
    have bound : (S i).entry (S i) t ≤ p := by
      cases i
      · exact r t ht
      exact l t ht
    unfold kernel
    have up : (((S i).entry (S i) t):ℝ) ≤ p := by exact_mod_cast bound
    rw [abs_le]
    constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α := ℝ) ((S i).entry (S i) t)]
  intro i j h t
  have opt : (S i).entry (S j) t = 0 ∨ (S i).entry (S j) t = p := by
    cases i <;> cases j
    · contradiction
    · rw [← Side.inv]
      exact bin _
    · exact bin _
    contradiction
  unfold kernel
  rcases opt with e | e <;> rw [e] <;> push_cast <;> field_simp <;> ring

end Full

end ConductorDescent.Interval.Peak
