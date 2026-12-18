module

public import ConductorDescent.Interval.Peak.Generate

/-!
# At most two ways to extend past the penultimate column size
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

variable {z v w : G}

theorem penultimate (q : Frame p K m H J) (more : ∃ t ∈ near K H.card, t ∉ H) :
    ∃ A B, Tight K m A B ∧ B.card = 2*H.card := by
  have l := q.lo
  have c := q.count
  have n := q.n
  have h := q.card
  obtain ⟨A,B,⟨b,ge⟩,max⟩ :=
    pick (fun A B => Tight K m A B ∧ 2*H.card ≤ B.card) (fun A _ => A.card)
      ⟨_,_,q.period,by omega⟩
  refine ⟨A,B,b,?_⟩
  by_contra ne
  obtain ⟨j,r⟩ := (q.parts b).2
  have big : 3*H.card ≤ B.card := by rcases h with h|h <;> rw [h] at r <;> omega
  have sub : A*near K H.card ⊆ A := by
    intro z hz
    by_contra out
    have next := adjoin q b (by omega) hz out
    have := b.size
    have sz := next.size
    rw [gain q b out] at sz
    have v := max _ _ ⟨next,by omega⟩
    rw [gain q b out] at v
    omega
  have eq := generates q more (period_group A) (in_periods sub)
  obtain ⟨x,hx⟩ := b.left
  have all : A = univ := by
    refine eq_univ_of_forall (fun z => ?_)
    have mem : x⁻¹*z ∈ periods A := by rw [eq]; exact mem_univ _
    simpa using period_mem.mp mem _ hx
  have size := b.size
  have := q.scale
  rw [all,card_univ] at size
  omega

theorem two_right (q : Frame p K m H J) (b : Tight K m A B) (two : B.card = 2*H.card) :
    ∃ v ∈ B, ∃ w ∈ B, B = ({v}*J) ∪ ({w}*J) := by
  obtain ⟨v,hv⟩ := b.right
  have ns : ¬B ⊆ {v}*J := by
    intro h
    have l := card_le_card h
    rw [card_singleton_mul,q.eq] at l
    have := q.left.positive
    omega
  obtain ⟨w,hw,d⟩ := not_subset.mp ns
  have l := completed_at q.period' q.right b.flip hv
  have r := completed_at q.period' q.right b.flip hw
  refine ⟨v,hv,w,hw,(eq_of_subset_of_card_le (union_subset l r) ?_).symm⟩
  rw [card_union_of_disjoint (distinct q.right (mt ClosedGroup.member.mpr d)),
    card_singleton_mul,card_singleton_mul,q.eq]
  omega

theorem turn_pillar (q : Frame p K m H J) {y : G}
    (hy : y ∈ ({v} : Finset G)*J) (hz : y ∈ ({z} : Finset G)*K) :
    z ∈ ({v} : Finset G)*K⁻¹ := by
  rw [ClosedGroup.member,mem_inv',mul_inv_rev,inv_inv]
  have u := q.right.inv (ClosedGroup.member.mp hy)
  have has : v ∈ ({z} : Finset G)*K := by
    apply completed_at q.period' q.right (q.period.shift z).flip hz
    rw [ClosedGroup.member]
    simpa using u
  exact ClosedGroup.member.mp has

theorem small_expansion (q : Frame p K m H J) (more : ∃ t ∈ near K H.card, t ∉ H) :
    ∃ A, A.Nonempty ∧ (A*near K H.card).card ≤ A.card+2*H.card ∧
      (A*near K H.card).card < Fintype.card G := by
  obtain ⟨A,B,b,two⟩ := penultimate q more
  obtain ⟨v,hv,w,hw,eq⟩ := two_right q b two
  have sub : A*near K H.card ⊆ ({v}*K⁻¹) ∪ ({w}*K⁻¹) := by
    intro z hz
    obtain ⟨x,hx,t,ht,rfl⟩ := mem_mul.mp hz
    have small := drop (z := x*t) b.toBox hx (H := H) (by rwa [inv_mul_cancel_left])
    have := q.left.positive
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (B ∩ ({x*t}*K)).card by omega)
    obtain ⟨i,j⟩ := mem_inter.mp hy
    rw [eq] at i
    exact mem_union.mpr ((mem_union.mp i).imp (fun h => turn_pillar q h j)
      (fun h => turn_pillar q h j))
  have left := pillars b.flip.toBox hv
  have right := pillars b.flip.toBox hw
  have l := card_le_card sub
  have r := card_le_card (subset_inter left right)
  have both := card_union_add_card_inter ({v}*K⁻¹) ({w}*K⁻¹)
  rw [card_singleton_mul,card_singleton_mul,card_inv] at both
  have := b.size
  have := q.period.size
  have := q.n
  have := q.count
  have := q.card
  have := q.lo
  exact ⟨A,b.left,by omega,by omega⟩

end Rectangle

end ConductorDescent.Interval.Peak
