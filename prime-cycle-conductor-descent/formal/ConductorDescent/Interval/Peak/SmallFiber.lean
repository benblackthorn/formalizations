module

public import ConductorDescent.Interval.Peak.Half

/-!
# Bounding the two parts of a rectangle in the exceptional set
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

private theorem concentrated (b : Box K A B) (g : ClosedGroup H)
    (odd : Odd H.card) (sub : A ⊆ H)
    (tiny : 2*K.card < H.card) (t : G) (same : ∀ v ∈ B, v*t⁻¹ ∈ H) :
    3*(A.card+B.card) ≤ 2*H.card := by
  let f := fun x : g.subgroup => x.val
  let j := fun x : g.subgroup => x.val*t
  have sz : Fintype.card g.subgroup = H.card := by
    rw [← Nat.card_eq_fintype_card,g.suborder]
  have inj : Function.Injective j := fun _ _ h => Subtype.ext (mul_right_cancel h)
  have a : (pull f A).card = A.card :=
    pull_eq (fun _ _ e => Subtype.ext e) fun x hx => ⟨⟨x,sub hx⟩,rfl⟩
  have c : (pull j B).card = B.card := by
    refine pull_eq inj ?_
    intro v hv
    exact ⟨⟨_, same v hv⟩,inv_mul_cancel_right v t⟩
  have ample : Box (pull j K) (pull f A) (pull j B) := by
    refine ⟨card_pos.mp (a.symm ▸ card_pos.mpr b.left),
      card_pos.mp (c.symm ▸ card_pos.mpr b.right),?_⟩
    intro x hx y hy
    rw [mem_pull] at hx hy ⊢
    change x.val⁻¹ * y.val * t ∈ K
    rw [mul_assoc]
    exact b.edge hx hy
  have h := pull_le inj K
  have w := half ample (sz.symm ▸ odd) (by omega)
  rwa [a,c,sz] at w

omit [Fintype G] in
private theorem split (b : Box K A B) (g : ClosedGroup H) (sub : A ⊆ H)
    {u v : G} (hu : u ∈ B) (hv : v ∈ B) (diff : v*u⁻¹ ∉ H) :
    2*A.card ≤ K.card := by
  let Z (s : G) := A.image (fun t => t⁻¹*s)
  have same (s : G) : (Z s).card = A.card :=
    card_image_of_injective _ (fun _ _ e => inv_injective (mul_right_cancel e))
  have dis : Disjoint (Z u) (Z v) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨d,hd,e⟩ := mem_image.mp hy
    apply diff
    have r := congrArg (fun y => d*y*u⁻¹) e
    change d*(d⁻¹*v)*u⁻¹ = d*(a⁻¹*u)*u⁻¹ at r
    rw [mul_inv_cancel_left,mul_assoc d (a⁻¹*u),mul_inv_cancel_right] at r
    rw [r]
    exact g.mul (sub hd) (g.inv (sub ha))
  have inclusion : Z u ∪ Z v ⊆ K :=
    union_subset (image_subset_iff.mpr fun _ h => b.edge h hu)
      (image_subset_iff.mpr fun _ h => b.edge h hv)
  have le := card_le_card inclusion
  rwa [card_union_of_disjoint dis,same,same,← two_mul] at le

theorem small_fiber (b : Box K A B) (g : ClosedGroup H) (odd : Odd H.card)
    (sub : A ⊆ H) (tiny : 2*K.card + 3 = H.card) :
    4*(A.card+B.card) + 1 < 3*H.card ∧ (15 ≤ H.card → 4*(A.card+B.card)+4 < 3*H.card) := by
  obtain ⟨u,hu⟩ := b.right
  by_cases same : ∀ v ∈ B, v*u⁻¹ ∈ H
  · have h := concentrated b g odd sub (by omega) u same
    obtain ⟨x,hx⟩ := b.left
    have := card_pos.mpr (show K.Nonempty from ⟨_,b.edge hx hu⟩)
    omega
  push Not at same
  obtain ⟨v,hv,h⟩ := same
  have le := split b g sub hu hv h
  obtain ⟨x,hx⟩ := b.left
  have a : B.card ≤ K.card := card_le_card_of_injOn (x⁻¹ * ·) (fun _ y => b.edge hx y)
    (fun _ _ _ _ e => mul_left_cancel e)
  omega

end Rectangle

end ConductorDescent.Interval.Peak
