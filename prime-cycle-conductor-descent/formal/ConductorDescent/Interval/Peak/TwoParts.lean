module

public import ConductorDescent.Interval.Peak.Occupied

/-!
# All representations of an exceptional lag use one coset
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

variable {X Y : Finset G} {x z t : G}

omit [Fintype G] in
theorem distinct (g : ClosedGroup H) (ne : x⁻¹*z ∉ H) :
    Disjoint (({x} : Finset G)*H) ({z}*H) := by
  apply disjoint_left.mpr
  intro y hy hz
  rw [ClosedGroup.member] at hy hz
  apply ne
  simpa [← mul_assoc] using g.mul hy (g.inv hz)

private theorem whole (s : Box K H B) (x : G) {u v : G}
    (hu : u ∈ ({x} : Finset G)*H) (hv : v ∉ ({x} : Finset G)*Bᶜ) :
    u⁻¹*v ∈ K := by
  rw [ClosedGroup.member] at hu hv
  have h := s.edge hu (by simpa using hv)
  simpa [mul_assoc] using h

theorem one_piece (s : Tight K m H B) (g : ClosedGroup H) (odd : Odd H.card)
    (r : Box K X Y) (tiny : 2*(K \ B).card+3 = H.card)
    (short : 2*(K \ B).card < Y.card)
    (bound : 2*m ≤ 2*(X.card+Y.card)+H.card+1)
    (ht : t ∈ K \ B) (hx : x ∈ X) (hy : x*t ∈ Y) (hz : z ∈ X) (hw : z*t ∈ Y) :
    x⁻¹*z ∈ H := by
  by_contra diff
  obtain ⟨u,v⟩ := cost s g odd r tiny ht hx hy
  obtain ⟨o,q⟩ := cost s g odd r tiny ht hz hw
  let U := ({x} : Finset G)*H ∪ {z}*H
  let W := ({x} : Finset G)*Bᶜ ∪ {z}*Bᶜ
  have uw : U.card = H.card + H.card := by
    unfold U
    rw [card_union_of_disjoint (distinct g diff),card_singleton_mul,
      card_singleton_mul]
  have ix : (X ∩ U).card ≤ (X ∩ ({x}*H)).card + (X ∩ ({z}*H)).card := by
    unfold U
    rw [inter_union_distrib_left]
    exact card_union_le _ _
  have iw : (Y ∩ W).card ≤ (Y ∩ ({x}*Bᶜ)).card + (Y ∩ ({z}*Bᶜ)).card := by
    unfold W
    rw [inter_union_distrib_left]
    exact card_union_le _ _
  have low := card_sdiff_add_card_inter Y W
  have rect : Box K (X ∪ U) (Y \ W) := by
    refine ⟨r.left.mono subset_union_left,card_pos.mp (by omega),?_⟩
    intro a ha b hb
    obtain ⟨f,l⟩ := mem_sdiff.mp hb
    rcases mem_union.mp ha with e|e
    · exact r.edge e f
    rcases mem_union.mp e with e|e
    · exact whole s.toBox x e (fun w => l (mem_union.mpr (.inl w)))
    exact whole s.toBox z e (fun w => l (mem_union.mpr (.inr w)))
  have e := s.bound rect
  have add := card_union_add_card_inter X U
  omega

end Rectangle

end ConductorDescent.Interval.Peak
