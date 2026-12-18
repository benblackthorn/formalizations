module

public import ConductorDescent.Interval.Peak.Rectangle

/-!
# Intersecting the rows and uniting the columns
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

omit [Fintype G] in
theorem Box.slide (l : Box K A B) (r : Box K C D) (meet : (A ∩ C).Nonempty) :
    Box K (A ∩ C) (B ∪ D) := by
  refine ⟨meet,l.right.mono subset_union_left,?_⟩
  intro x hx y hy
  obtain ⟨a,c⟩ := mem_inter.mp hx
  exact (mem_union.mp hy).elim (fun h => l.edge a h) (fun h => r.edge c h)

omit [Fintype G] in
theorem Tight.meet (l : Tight K m A B) (r : Tight K m C D)
    (small : A.card + C.card ≤ m) (left : (A ∩ C).Nonempty) :
    (B ∩ D).Nonempty := by
  have h := l.bound (l.toBox.slide r.toBox left)
  have e := l.size
  have f := r.size
  have a := card_pos.mpr left
  have t := card_union_add_card_inter B D
  exact card_pos.mp (by omega)

omit [Fintype G] in
theorem Tight.slide (l : Tight K m A B) (r : Tight K m C D)
    (left : (A ∩ C).Nonempty) (right : (B ∩ D).Nonempty) :
    Tight K m (A ∩ C) (B ∪ D) := by
  have step := l.toBox.slide r.toBox left
  have lb := l.bound step
  have rb := l.bound.flip (l.toBox.flip.slide r.toBox.flip right)
  have e := l.size
  have f := r.size
  have a := card_union_add_card_inter A C
  have b := card_union_add_card_inter B D
  exact ⟨step,l.bound,by omega⟩

omit [Fintype G] in
theorem Tight.hull (l : Tight K m A B) (r : Tight K m C D)
    (left : (A ∩ C).Nonempty) (right : (B ∩ D).Nonempty) :
    Tight K m (A ∪ C) (B ∩ D) := by
  have t := (l.flip.slide r.flip right left).flip
  rwa [inv_inv] at t

omit [Group G] in
/-- Maximize a statistic over pairs of subsets satisfying a condition. -/
theorem pick (P : Finset G → Finset G → Prop) (f : Finset G → Finset G → ℕ)
    (ex : ∃ X Y, P X Y) :
    ∃ X Y, P X Y ∧ ∀ A B, P A B → f A B ≤ f X Y := by
  let pairs := univ.filter fun z : Finset G × Finset G => P z.1 z.2
  obtain ⟨X,Y,h⟩ := ex
  have good : pairs.Nonempty := ⟨(X,Y),mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨⟨A,B⟩,mem,best⟩ := exists_max_image pairs (fun z => f z.1 z.2) good
  exact ⟨A,B,(mem_filter.mp mem).2,fun C D p => best (C,D) (mem_filter.mpr ⟨mem_univ _,p⟩)⟩

omit [Group G] in
theorem least (P : Finset G → Finset G → Prop) (ex : ∃ X Y, P X Y) :
    ∃ X Y, P X Y ∧ ∀ A B, P A B → X.card ≤ A.card := by
  obtain ⟨X,Y,h,f⟩ := pick P (fun S _ => Fintype.card G - S.card) ex
  refine ⟨X,Y,h,fun S T e => ?_⟩
  have v := f S T e
  have u := card_le_univ X
  have w := card_le_univ S
  omega

omit [Fintype G] in
theorem start (a : K.Nonempty) : Box K {1} K := by
  refine ⟨singleton_nonempty _,a,?_⟩
  intro x hx y hy
  rw [mem_singleton.mp hx,inv_one,one_mul]
  exact hy

theorem maximum (a : K.Nonempty) : ∃ m A B, Tight K m A B := by
  obtain ⟨X,Y,h,f⟩ := pick (Box K) (fun S T => S.card+T.card) ⟨_,_,start a⟩
  exact ⟨_,X,Y,⟨h,fun A B => f A B,rfl⟩⟩

end Rectangle

end ConductorDescent.Interval.Peak
