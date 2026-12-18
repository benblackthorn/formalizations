module

public import ConductorDescent.Interval.FifthTotals

/-!
# A flat triangle and its singleton

If the common thirty-fifth power is nonidentity, each nonidentity lag
must supply that ratio at least five times, for a total of at least
seventy-five occurrences across the two rows.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r q : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {t : G} {z w : ℂ}

omit [Group G] in
theorem Layout.ends_bound (L : Layout k A) (good : NontrivialRatio z) :
    L.ends 35 z + (L.vertices 35 1).card ≤ 3 := by
  have first : Disjoint (L.vertices 35 z) (L.vertices 35 z⁻¹) := by
    apply disjoint_left.mpr
    intro i h g
    exact good.diff ((mem_filter.mp g).2.symm.trans (mem_filter.mp h).2)
  have second : Disjoint (L.vertices 35 z ∪ L.vertices 35 z⁻¹) (L.vertices 35 1) := by
    apply disjoint_left.mpr
    intro i h g
    rcases mem_union.mp h with hit | hit
    · exact good.ne ((mem_filter.mp hit).2.symm.trans (mem_filter.mp g).2)
    exact inv_ne_one.mpr good.ne ((mem_filter.mp hit).2.symm.trans (mem_filter.mp g).2)
  unfold ends
  rw [← card_union_of_disjoint first,← card_union_of_disjoint second]
  exact (card_le_univ _).trans_eq (by simp)

omit [Group G] in
theorem Layout.small (hk : 0 < k) (flat : L.Flat 35) (good : NontrivialRatio z) :
    L.tally 35 z ≤ 15 := by
  have := L.ends_bound good
  rw [Layout.tally,L.sides_empty hk flat good.ne]
  omega

omit [Group G] in
theorem Layout.away (flat : L.Flat 35) (ne : L.label 0 ^ 35 ≠ 1) :
    (L.vertices 35 1).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact ne ((flat 0 i).trans (mem_filter.mp hi).2)

theorem Layout.hits (hk : 0 < k) (l : L.Pentagons) (flat : L.Flat 35) (nt : t ≠ 1) :
    0 < powerCount 35 (L.label 0 ^ 35) (products t A) := by
  obtain ⟨y,e⟩ := card_eq_one.mp (L.single.trans l.single)
  have hit : y ∈ univ.filter (fun x => L.site x = none) := by rw [e]; simp
  have atY : L.site y = none := (mem_filter.mp hit).2
  have src : L.site (y*t⁻¹) ≠ none := by
    intro bad
    have mem : y*t⁻¹ ∈ univ.filter (fun x => L.site x = none) :=
      mem_filter.mpr ⟨mem_univ _,bad⟩
    rw [e,mem_singleton] at mem
    exact nt (inv_eq_one.mp (mul_left_cancel (mem.trans (mul_one y).symm)))
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp src
  apply Multiset.count_pos.mpr
  refine Multiset.mem_map.mpr ⟨_,Multiset.mem_map.mpr ⟨y*t⁻¹,mem_univ_val _,rfl⟩,?_⟩
  rw [inv_mul_cancel_right,star_eq_inv hk.ne' (L.row _),L.mark _ atY,inv_one,mul_one,
    L.projected hi,flat i 0]

theorem Based.singleton_quota (h : Based k A B) (hk : 0 < k)
    (n : Fintype.card G = 16) (l : L.Pentagons) (u : R.Pentagons)
    (flat : L.Flat 35) (ne : L.label 0 ^ 35 ≠ 1) :
    75 ≤ L.tally 35 (L.label 0 ^ 35) + R.tally 35 (L.label 0 ^ 35) := by
  refine total_lower hk l u n (by decide) ne 5 fun t nt => ?_
  have := h.multiple (dvd_refl 35) ne nt
  have := Layout.hits hk l flat nt
  omega

end ConductorDescent.Interval.SignedEven
