module

public import ConductorDescent.Interval.Peak.Near

/-!
# Extending a maximum rectangle by one row coset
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

variable {x z : G}

theorem drop (b : Box K A B)
    (hx : x ∈ A) (d : x⁻¹*z ∈ near K H.card) :
    B.card ≤ (B ∩ ({z}*K)).card + H.card := by
  have l := pillars b hx
  have bound := at_x.mp d
  have small := card_le_card (union_subset l
    (show ({x}*K) ∩ ({z}*K) ⊆ {x}*K from inter_subset_left))
  rw [card_singleton_mul] at small
  have := card_union_add_card_inter B (({x}*K) ∩ ({z}*K))
  rw [← inter_assoc,inter_eq_left.mpr l] at this
  omega

omit [Fintype G] in
theorem y_in {u : G} (g : ClosedGroup H) (s : Tight K m H K) (b : Tight K m A B)
    (hu : u ∈ A) (hz : u ∈ ({z} : Finset G)*H) : z ∈ A := by
  have e := g.coset (ClosedGroup.member.mp hz)
  apply completed_at s g b hu
  rw [← e,ClosedGroup.member,inv_mul_cancel]
  exact g.unit

theorem gain (q : Frame p K m H J) (b : Tight K m A B) (out : z ∉ A) :
    (A ∪ ({z}*H)).card = A.card+H.card := by
  have dis : Disjoint A ({z}*H) :=
    disjoint_left.mpr (fun _ l r => out (y_in q.left q.period b l r))
  rw [card_union_of_disjoint dis,card_singleton_mul]

theorem extend (q : Frame p K m H J) (b : Tight K m A B) (big : H.card < B.card)
    (hx : x ∈ A) (d : x⁻¹*z ∈ near K H.card) (out : z ∉ A) :
    Tight K m (A ∪ ({z}*H)) (B ∩ ({z}*K)) := by
  have height := gain q b out
  have height' := drop b.toBox hx d
  have u := q.period.shift z
  have r : Box K (A ∪ ({z}*H)) (B ∩ ({z}*K)) := by
    refine ⟨b.left.mono subset_union_left,card_pos.mp (by omega),?_⟩
    intro x hx y hy
    obtain ⟨l,r⟩ := mem_inter.mp hy
    exact (mem_union.mp hx).elim (fun h => b.edge h l) (fun h => u.edge h r)
  have := b.bound r
  have := b.size
  exact ⟨r,b.bound,by omega⟩

theorem adjoin (q : Frame p K m H J) (b : Tight K m A B) (big : H.card < B.card)
    (hz : z ∈ A*near K H.card) (out : z ∉ A) :
    Tight K m (A ∪ ({z}*H)) (B ∩ ({z}*K)) := by
  obtain ⟨x,hx,t,ht,rfl⟩ := mem_mul.mp hz
  exact extend q b big hx (by rwa [inv_mul_cancel_left]) out

end Rectangle

end ConductorDescent.Interval.Peak
