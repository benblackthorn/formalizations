module

public import ConductorDescent.Interval.Peak.Common

/-!
# A count over the original translates, with repetitions
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Rectangle

open scoped Pointwise

variable {K A B C D H J : Finset G} {m h : ℕ}

/-- An original translate has a row with the specified representative. -/
noncomputable def point (A : Finset G) (x g : G) : ℕ :=
  if g*x ∈ A then 1 else 0

/-- An original translate contains the specified join. -/
noncomputable def pair (e : Edge p G) (x y g : G) : ℕ :=
  if g*x ∈ e.left ∧ g*y ∈ e.right then 1 else 0

theorem point_sum (A : Finset G) (x : G) : (∑ g, point A x g) = A.card := by
  refine (Equiv.sum_comp (Equiv.mulRight x) (fun z => if z ∈ A then 1 else 0)).trans ?_
  simp

theorem pair_sum (e : Edge p G) (x y : G) :
    (∑ g, pair e x y g) = cuts e.left e.right (x⁻¹*y) := by
  let f (z : G) := if z ∈ e.left then (if z*(x⁻¹*y) ∈ e.right then 1 else 0 : ℕ) else 0
  have sum := Equiv.sum_comp (Equiv.mulRight x) f
  simp only [f,Equiv.coe_mulRight,mul_assoc,mul_inv_cancel_left] at sum
  conv_rhs at sum => rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [cuts,card_filter,← sum]
  exact sum_congr rfl (fun _ _ => by simp [pair,ite_and])

omit [Fintype G] [Group G] in
private theorem total (X Y T Z W U V : Prop)
    [Decidable X] [Decidable Y] [Decidable T] [Decidable Z]
    [Decidable W] [Decidable U] [Decidable V]
    (l : X → U) (r : Y → V) (out : X → T → V ∧ ¬Z ∧ ¬W)
    (both : Z → W → U) :
    (if Z ∧ Y then 1 else 0 : ℕ) + (if W ∧ Y then 1 else 0) +
    2*(if X ∧ T then 1 else 0) + (if X then 1 else 0) + (if Y then 1 else 0) ≤
    2*(if V then 1 else 0) + (if U then 1 else 0) + (if X ∧ Y then 1 else 0) := by
  by_cases d : X ∧ T
  · obtain ⟨v,z,w⟩ := out d.1 d.2
    by_cases h : Y <;> simp [d.1,d.2,v,z,w,l d.1,h]
  rw [ite_eq_right d]
  by_cases y : Y
  · simp only [y,r y,and_true,ite_true]
    by_cases u : U
    · rw [ite_eq_left u]
      split_ifs <;> omega
    have x := mt l u
    by_cases z : Z
    · simp [x,z,u,mt (both z) u]
    simp only [u,x,z,ite_false]
    split <;> omega
  simp only [y,and_false,ite_false]
  by_cases x : X
  · simp [x,l x]
  simp [x]

theorem charge {e : Edge p G} (F U : Finset G) (l : e.left ⊆ F) (r : e.right ⊆ U)
    (x t z w y : G)
    (out : ∀ g, g*x ∈ e.left → g*t ∈ e.right → g*y ∈ U ∧ g*z ∉ e.left ∧ g*w ∉ e.left)
    (both : ∀ g, g*z ∈ e.left → g*w ∈ e.left → g*x ∈ F) :
    cuts e.left e.right (z⁻¹*y) + cuts e.left e.right (w⁻¹*y) + 2*cuts e.left e.right (x⁻¹*t) +
      e.left.card + e.right.card ≤ 2*U.card + F.card + cuts e.left e.right (x⁻¹*y) := by
  have bound (g : G) :
      pair e z y g + pair e w y g + 2*pair e x t g + point e.left x g + point e.right y g ≤
      2*point U y g + point F x g + pair e x y g :=
    total _ _ _ _ _ _ _ (fun h => l h) (fun h => r h) (out g) (both g)
  have a := sum_le_sum (s := univ) (fun g _ => bound g)
  simpa only [sum_add_distrib,← mul_sum,pair_sum,point_sum] using a

end Rectangle

end ConductorDescent.Interval.Peak
