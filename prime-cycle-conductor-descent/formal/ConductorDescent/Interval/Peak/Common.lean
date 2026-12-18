module

public import ConductorDescent.Interval.Peak.OffColumn

/-!
# A column shared by every translate through a missing join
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

variable {e : Edge p G} {x t : G} {F U : Finset G}

omit [Fintype G] in
theorem exposed (a : Tight K m A B) (b : Box K F U) (bad : t ∉ B) (ht : t ∈ U) :
    ¬ A ⊆ F := fun sub => bad (a.close' (fun _ h => b.edge (sub h) ht))

omit [Fintype G] in
theorem unshift {x u : G} : x ∈ ({u⁻¹} : Finset G)*A ↔ u*x ∈ A := by
  rw [ClosedGroup.member,inv_inv]

theorem first_missing (a : Short K m H.card A B) (q : Frame p K m H J)
    (eq : e.support = K) (hx : x ∈ A) (ht : t ∈ extra K B x) :
    ∃ F U, Tight K m F U ∧ x ∈ F ∧ extra K B x ⊆ U ∧ H.card < F.card := by
  obtain ⟨lag,bad⟩ := mem_extra.mp ht
  obtain ⟨u,hu,v,hv,r⟩ := e.product (eq.symm ▸ lag)
  let z := u*x⁻¹
  have l : z*x ∈ e.left := by simpa [z] using hu
  have d : z*t ∈ e.right := by
    dsimp [z]
    rwa [mul_assoc,← r,mul_inv_cancel_left]
  have sx := unshift.mpr (q.left.inside _ l)
  have st := unshift.mpr (q.right.inside _ d)
  have tr := (q.cover eq).shift z⁻¹
  have big := (q.original eq).l
  have small := a.width q eq
  have w := card_le_card (q.right.inside e.right)
  have c := e.sizes
  refine ⟨_,_,tr,sx,a.includes q tr (by rw [card_singleton_mul];omega) hx sx
    (exposed a.toTight tr.toBox bad st),by rwa [card_singleton_mul]⟩

theorem common (a : Short K m H.card A B) (q : Frame p K m H J)
    (eq : e.support = K) (hx : x ∈ A) (large : 3*H.card ≤ A.card) :
    ∃ y ∈ B, ∀ ⦃F U⦄, Tight K m F U → x ∈ F → extra K B x ⊆ U → y ∈ U := by
  obtain ⟨size,big⟩ := large_extra q a hx large
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (extra K B x).card by omega)
  let P := fun F U => Tight K m F U ∧ x ∈ F ∧ extra K B x ⊆ U ∧ H.card < F.card
  obtain ⟨W,V,⟨s,l,r,c⟩,max⟩ := pick P (fun Z _ => Z.card)
    (first_missing a q eq hx ht)
  have bound := (a.both (C := W) (D := V)
    ⟨s,c,big.trans_le (card_le_card r)⟩).2
  have both : (B ∩ V).Nonempty := by
    by_contra neg
    have sub : V ⊆ extra K B x := by
      intro v hv
      exact mem_extra.mpr ⟨s.edge l hv,fun h => neg ⟨v,mem_inter.mpr ⟨h,hv⟩⟩⟩
    have := card_le_card sub
    have := q.left.positive
    omega
  obtain ⟨y,hy⟩ := both
  refine ⟨y,(mem_inter.mp hy).1,?_⟩
  intro F U f col sub
  have tr := s.hull f ⟨x,mem_inter.mpr ⟨l,col⟩⟩ ⟨t,mem_inter.mpr ⟨r ht,sub ht⟩⟩
  have w := max _ _ ⟨tr,mem_union.mpr (.inl l),subset_inter r sub,
    c.trans_le (card_le_card subset_union_left)⟩
  have same : W = W ∪ F := eq_of_subset_of_card_le subset_union_left w
  rw [← same] at tr
  have v := s.same' tr
  exact (mem_inter.mp (show y ∈ V ∩ U from v ▸ (mem_inter.mp hy).2)).2

end Rectangle

end ConductorDescent.Interval.Peak
