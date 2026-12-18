module

public import ConductorDescent.Interval.Peak.LastStep

/-!
# There are at most three cosets of small moves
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
theorem disjoint_right (g : ClosedGroup A) {t : G} (out : t ∉ A) :
    Disjoint A (A*{t}) := by
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨y,hy,u,hu,rfl⟩ := mem_mul.mp hw
  rw [mem_singleton.mp hu] at hz
  apply out
  simpa using g.mul (g.inv hy) hz

omit [Fintype G] in
theorem twice (g : ClosedGroup A) (unit : 1 ∈ D) (out : ¬ D ⊆ A) :
    2*A.card ≤ (A*D).card := by
  obtain ⟨t,ht,u⟩ := not_subset.mp out
  have sub : A ⊆ A*D := fun x hx => mem_mul.mpr ⟨x,hx,1,unit,mul_one x⟩
  have r : A*{t} ⊆ A*D := mul_subset_mul (Subset.refl _) (singleton_subset_iff.mpr ht)
  have l := card_le_card (union_subset sub r)
  rwa [card_union_of_disjoint (disjoint_right g u),card_mul_singleton,← two_mul] at l

theorem closed_box (a : A.Nonempty) (b : (A*D).card < Fintype.card G) :
    Box Dᶜ A (A*D)ᶜ := by
  refine ⟨a,card_pos.mp (by rw [card_compl];omega),?_⟩
  intro x hx y hy
  exact mem_compl.mpr (fun h => mem_compl.mp hy (mem_mul.mpr
    ⟨x,hx,_,h,mul_inv_cancel_left _ _⟩))

theorem small_product (a : A.Nonempty) (b : (A*D).card < Fintype.card G)
    (small : (A*D).card ≤ A.card+2*h) (sym : Dᶜ⁻¹=Dᶜ) :
    ∃ r L B, ClosedGroup L ∧ Tight Dᶜ r L B ∧ (L*D).card ≤ L.card+2*h := by
  have e := closed_box a b
  obtain ⟨x,hx⟩ := e.left
  obtain ⟨y,hy⟩ := e.right
  obtain ⟨r,L,B,g,s,_⟩ := least_either (show Dᶜ.Nonempty from ⟨_,e.edge hx hy⟩)
  rw [sym,or_self] at s
  have u := s.bound e
  have w := s.size
  have o := opposite s
  rw [compl_compl] at o
  rw [card_compl] at u
  have v := card_le_univ (A*D)
  refine ⟨_,_,_,g,s,?_⟩
  rw [← o,card_compl]
  omega

theorem three_moves (q : Frame p K m H J) (more : ∃ t ∈ near K H.card, t ∉ H) :
    (near K H.card).card ≤ 3*H.card := by
  obtain ⟨A,a,b,c⟩ := small_expansion q more
  obtain ⟨r,L,B,g,s,f⟩ := small_product a c b near_symm
  have sub : H ⊆ L := by
    intro t ht
    apply s.close
    intro z hz
    have h := mem_compl.mp (inside s.toBox g hz)
    exact mem_compl.mpr fun e => h (by simpa using q.left_mul ht e)
  have only : ¬ near K H.card ⊆ L := by
    intro i
    have e := generates q more g i
    obtain ⟨y,hy⟩ := s.right
    have k : y ∈ L := e.symm ▸ mem_univ _
    have d := mem_compl.mp (s.edge k hy)
    exact d (by rw [inv_mul_cancel];exact q.unit q.left.unit)
  have two := twice g (q.unit q.left.unit) only
  have dv : H.card ∣ L.card := q.left.dvd (fun _ l _ h => g.mul l (sub h))
  have n := q.n
  have lo := q.lo
  have o := Odd.of_dvd_nat (show Odd (Fintype.card G) from ⟨2*p-1,by omega⟩) g.order
  obtain ⟨i,v⟩ := o
  have := card_le_card (g.inside' (near K H.card))
  rcases q.card with h|h <;> rw [h] at dv <;> omega

end Rectangle

end ConductorDescent.Interval.Peak
