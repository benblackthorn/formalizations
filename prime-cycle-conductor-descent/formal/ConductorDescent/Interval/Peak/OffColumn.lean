module

public import ConductorDescent.Interval.Peak.LeastProper

/-!
# A translate meeting the shortest side in two cosets contains it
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

variable {x y : G} {F U : Finset G}

/-- The neighbors of x outside the original right side. -/
@[expose] noncomputable def extra (K B : Finset G) (x : G) := (({x} : Finset G)*K) \ B

omit [Fintype G] in
theorem mem_extra : y ∈ extra K B x ↔ x⁻¹*y ∈ K ∧ y ∉ B := by
  rw [extra,mem_sdiff,ClosedGroup.member]

omit [Fintype G] in
theorem pillars (a : Box K A B) (hx : x ∈ A) : B ⊆ {x}*K :=
  fun _ hy => ClosedGroup.member.mpr (a.edge hx hy)

theorem large_extra (q : Frame p K m H J) (a : Short K m H.card A B) (hx : x ∈ A)
    (large : 3*H.card ≤ A.card) :
    (extra K B x).card+H.card=A.card ∧ H.card < (extra K B x).card := by
  have s := a.size
  have t := q.period.size
  have v := q.left.positive
  rw [extra,card_sdiff_of_subset (pillars a.toBox hx),card_singleton_mul]
  omega

omit [Fintype G] in
theorem has_two (g : ClosedGroup H) (s : Tight K m H K)
    (a : Tight K m A B) {z : G} (hx : x ∈ A) (hz : z ∈ A) (ne : x⁻¹*z ∉ H) :
    H.card < A.card := by
  by_contra! h
  have sub := completed_at s g a hx
  have eq := eq_of_subset_of_card_le sub (by rwa [card_singleton_mul])
  exact ne (ClosedGroup.member.mp (eq.symm ▸ hz))

omit [Fintype G] in
theorem Short.meets (a : Short K m h A B) (t : Tight K m F U)
    (wide : A.card ≤ U.card) (hit : (A ∩ F).Nonempty) :
    Tight K m (A ∩ F) (B ∪ U) := by
  have := t.size
  exact a.toTight.slide t hit (a.toTight.meet t (by omega) hit)

omit [Fintype G] in
theorem Short.subset (a : Short K m h A B) (t : Tight K m F U)
    (wide : A.card ≤ U.card) (two : h < (A ∩ F).card) : A ⊆ F := by
  have e := a.meets t wide (card_pos.mp (by omega))
  have l : h < (B ∪ U).card := a.r.trans_le (card_le_card subset_union_left)
  have h := (a.both (C := A ∩ F) (D := B ∪ U) ⟨e,two,l⟩).1
  exact (eq_of_subset_of_card_le inter_subset_left h) ▸
    (show A ∩ F ⊆ F from inter_subset_right)

theorem Short.together (a : Short K m H.card A B) (q : Frame p K m H J)
    (t : Tight K m F U) (wide : A.card ≤ U.card)
    {z : G} (hx : x ∈ A) (hz : z ∈ A) (fx : x ∈ F) (fz : z ∈ F)
    (ne : x⁻¹*z ∉ H) : A ⊆ F := by
  have left := mem_inter.mpr ⟨hx,fx⟩
  exact a.subset t wide (has_two q.left q.period (a.meets t wide ⟨x,left⟩)
    left (mem_inter.mpr ⟨hz,fz⟩) ne)

theorem Short.includes (a : Short K m H.card A B) (q : Frame p K m H J)
    (t : Tight K m F U) (wide : A.card ≤ U.card) (hx : x ∈ A) (fx : x ∈ F)
    (ne : ¬ A ⊆ F) : extra K B x ⊆ U := by
  have e := a.meets t wide ⟨x,mem_inter.mpr ⟨hx,fx⟩⟩
  have small := le_of_not_gt (mt (a.subset t wide) ne)
  have sub := pillars e.toBox (mem_inter.mpr ⟨hx,fx⟩)
  have w := e.size
  have v := q.period.size
  have eq := eq_of_subset_of_card_le sub (by rw [card_singleton_mul];omega)
  intro y hy
  exact (mem_union.mp (eq.symm ▸ (mem_sdiff.mp hy).1)).resolve_left (mem_extra.mp hy).2

end Rectangle

end ConductorDescent.Interval.Peak
