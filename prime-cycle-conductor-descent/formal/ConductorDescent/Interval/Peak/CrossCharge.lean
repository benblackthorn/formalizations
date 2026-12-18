module

public import ConductorDescent.Interval.Peak.Charges

/-!
# Three representatives force too many joins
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

variable {e f : Edge p G} {x z w y t : G}

omit [Fintype G] in
theorem pick_three (big : 3*H.card ≤ A.card) (pos : 0 < H.card) (x : G) :
    ∃ z ∈ A, ∃ w ∈ A, x⁻¹*z ∉ H ∧ x⁻¹*w ∉ H ∧ z⁻¹*w ∉ H := by
  have one : ¬ A ⊆ {x}*H := by
    intro sub
    have := card_le_card sub
    rw [card_singleton_mul] at this
    omega
  obtain ⟨z,hz,ne⟩ := not_subset.mp one
  have two : ¬ A ⊆ ({x}*H) ∪ ({z}*H) := by
    intro sub
    have := (card_le_card sub).trans (card_union_le _ _)
    rw [card_singleton_mul,card_singleton_mul] at this
    omega
  obtain ⟨w,hw,v⟩ := not_subset.mp two
  rw [mem_union,ClosedGroup.member,ClosedGroup.member] at v
  exact ⟨z,hz,w,hw,mt ClosedGroup.member.mpr ne,mt Or.inl v,mt Or.inr v⟩

theorem across (a : Short K m H.card A B) (q : Frame p K m H J)
    (eq : e.support=K) (hx : x ∈ A) (hz : z ∈ A) (hw : w ∈ A)
    (xz : x⁻¹*z ∉ H) (xw : x⁻¹*w ∉ H) (zw : z⁻¹*w ∉ H)
    (ht : t ∈ extra K B x)
    (shared : ∀ ⦃F U⦄, Tight K m F U → x ∈ F → extra K B x ⊆ U → y ∈ U) :
    cuts e.left e.right (z⁻¹*y) + cuts e.left e.right (w⁻¹*y) +
      2*cuts e.left e.right (x⁻¹*t) ≤ p+2*(H.card-1)+cuts e.left e.right (x⁻¹*y) := by
  have r := q.cover eq
  have rt (g : G) := r.shift g⁻¹
  have useX (g u : G) (h : g*u ∈ e.left) :
      u ∈ ({g⁻¹} : Finset G)*(e.left*H) := unshift.mpr (q.left.inside _ h)
  have size := e.sizes
  have top := a.width q eq
  have br := card_le_card (q.right.inside e.right)
  have bl := card_le_card (q.left.inside e.left)
  have wide (g : G) : A.card ≤ (({g⁻¹} : Finset G)*(e.right*J)).card := by
    rw [card_singleton_mul]
    omega
  have applyOne : ∀ g, g*x ∈ e.left → g*t ∈ e.right →
      g*y ∈ e.right*J ∧ g*z ∉ e.left ∧ g*w ∉ e.left := by
    intro g h l
    have i := useX _ _ h
    have j := unshift.mpr (q.right.inside _ l)
    have bad := exposed a.toTight (rt g).toBox (mem_extra.mp ht).2 j
    have all := a.includes q (rt g) (wide g) hx i bad
    exact ⟨unshift.mp (shared (rt g) i all),
      fun k => bad (a.together q (rt g) (wide g) hx hz i (useX _ _ k) xz),
      fun k => bad (a.together q (rt g) (wide g) hx hw i (useX _ _ k) xw)⟩
  have bound := charge (e := e) _ _ (q.left.inside _) (q.right.inside _)
    x t z w y applyOne (fun g h l => unshift.mp
      (a.together q (rt g) (wide g) hz hw (useX _ _ h) (useX _ _ l) zw hx))
  have := q.scale
  have := r.size
  omega

theorem two_cosets (a : Short K m H.card A B) (q : Frame p K m H J)
    (j : Joined e f K) : A.card = 2*H.card := by
  by_contra ne
  have large := a.gap q ne
  obtain ⟨x,hx⟩ := a.left
  obtain ⟨z,hz,w,hw,u,v,s⟩ := pick_three large q.left.positive x
  obtain ⟨y,hy,cy⟩ := common a q j.first hx large
  obtain ⟨t,ht⟩ := card_pos.mp ((q.left.positive).trans (large_extra q a hx large).2)
  have l := across a q j.first hx hz hw u v s ht cy
  have r := across a q j.second hx hz hw u v s ht cy
  have := j.weight _ (a.edge hz hy)
  have := j.weight _ (a.edge hw hy)
  have := j.weight _ (mem_extra.mp ht).1
  have := j.weight _ (a.edge hx hy)
  have := q.card
  have := q.lo
  omega

end Rectangle

end ConductorDescent.Interval.Peak
